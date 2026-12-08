-- Prove2me | Theorems.hex_4a.hex_b4.Thm_QMACollapse_lemma_3_3
-- name    : QMACollapse.lemma_3_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T04:51:54.006419+00:00
-- url     : https://prove2.me/theorems/4ab4f3c2-f47e-5889-9b7d-6f65eac43efa
-- title:
--   Lemma 3.3: for every QPT server, Σ_t E_X ⟨ζ_{X,t}|M_{t,y_{t,0},y_{t,1}}|ζ_{X,t}⟩ ≤ 2^{1−n} + negl(λ)
-- statement:
--   For the protocol of §3.1 ($n=\lambda$, $T=\mathrm{poly}(\lambda)$ a power of 2) with a pseudorandom function $f$ (Definition 2.3), for every QPT server with first stage $A$ and second-stage POVM $\{M_{t,y_0,y_1}\}$, the second stage acting trivially on the register $D$ of $d$, there is a negligible $\mu$ with
--   $$\sum_{t\in\{0,1\}^{\log T}}\mathop{\mathbb E}_X\langle\zeta_{X,t}|M_{t,y_{t,0},y_{t,1}}|\zeta_{X,t}\rangle\le2^{1-n}+\mu(\lambda).$$
--
--   Differences from the source:
--   - generalization: assuming quantum-secure one-way functions (the protocol uses a PRF built from them [Zha12]) → for every efficient keyed function f satisfying Definition 2.3, the protocol instantiated with f; reason: the proof uses only Definition 2.3; [Zha12] gives such an f from any quantum-secure OWF, which recovers the printed statement
--   - encoding: an arbitrary QPT server with auxiliary state → a stage server: the client's quantum message on its first wires, a workspace in an arbitrary unit pure state, each stage loading the client's classical message by X gates, applying a circuit and measuring its reply; reason: the proof of Theorem 3.1 (p. 11) takes the auxiliary state pure; mixed advice is purified at polynomial cost
--   - encoding: T = poly(λ) a power of 2, log T → T = 2^τ(λ) with 2^τ polynomially bounded; reason: same instances
--   - encoding: M_{t,y0,y1} on BL after V_t → (U₂X^{L_t})† Π_{(y0,y1)} (U₂X^{L_t}) on the server's register, L_t = (t, {y_{u,0}, y_{u,1}}_{u≠t}) loaded by X gates; reason: V_t appends the client's final message; folding it into M gives the same quadratic forms
--   - encoding: the client's copy D of d, on which the server's later operations and M act trivially (pp. 11, 14) → hypothesis hD: the second stage touches none of the first stage's reply wires (the server may copy d elsewhere first); reason: same servers; without it ζ_{X,t} stays coherent on D and a second stage that Hadamards D after Π_X learns k_{i,0}⊕k_{i,1} and the sum is about 1/2 at T = 2
-- source:
--   Bartusek, Malavolta, Succinct Arguments for QMA from Collapsing Hash Functions, arXiv:2609.35633v1, Lemma 3.3, p. 13

import Mathlib
import Definitions.hex_e6.hex_8d.Def_QMACollapse_Claw

set_option autoImplicit false

open Matrix
open scoped ComplexOrder
open QMAPerfectCompleteness.Main
open QAlgorithms.Complexity (Str PromiseProblem)

namespace QMACollapse

/-- **Lemma 3.3** (p. 13). For the protocol of §3.1 with `n = λ`, `T = 2^τ = poly(λ)` and a
pseudorandom function `f` (Definition 2.3, obtained from quantum-secure one-way functions
[Zha12]), for every QPT server there is a negligible `μ` with
`Σ_t E_X ⟨ζ_{X,t}| M_{t, y_{t,0}, y_{t,1}} |ζ_{X,t}⟩ ≤ 2^{1−n} + μ(λ)`, where `A` and `M` are the
server's two stages. As in the proof of Theorem 3.1 (p. 11: "all its subsequent operations act
trivially on D"; p. 14: "`V_t` and `M_{t,y_{t,0},y_{t,1}}` act trivially on D"), the second stage
does not touch the register `D` (the wires of the first stage's reply `d`); the server may keep
its own copy of `d` elsewhere. -/
theorem lemma_3_3 (τ : ℕ → ℕ) (hT : PolyBound fun lam => 2 ^ τ lam)
    (f : KeyedFn τ fun lam => lam + lam) (hf : IsPRF f)
    (S : (lam : ℕ) → StageServer (msgLen lam (τ lam) lam) 2) (hS : IsQPTStageServer S)
    (hD : ∀ lam, ((S lam).stages 1).Avoids (· ∈ ((S lam).stages 0).outW)) :
    ∃ μ : ℕ → ℝ, Negligible μ ∧ ∀ lam,
      ∑ t : Basis (τ lam), avg (fun X : ClawRand lam (τ lam) lam =>
        (inner ℂ (zeta (f lam) (firstStageOp (S lam)) ((S lam).stages 0).outW (S lam).alpha X t)
          (act (secondStagePOVM (f lam) (S lam) X.1 t (f lam X.1 t))
            (zeta (f lam) (firstStageOp (S lam)) ((S lam).stages 0).outW (S lam).alpha X t))).re)
        ≤ (2 : ℝ) ^ ((1 : ℤ) - lam) + μ lam := by sorry

end QMACollapse
