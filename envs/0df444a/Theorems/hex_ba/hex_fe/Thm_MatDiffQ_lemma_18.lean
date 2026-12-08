-- Prove2me | Theorems.hex_ba.hex_fe.Thm_MatDiffQ_lemma_18
-- name    : MatDiffQ.lemma_18
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:30:21.840706+00:00
-- url     : https://prove2.me/theorems/bafe9b26-fc0b-5a89-a049-fdf529df3b75
-- title:
--   Lemma 18 — block-encoding of V_A(s) (corrected: max{1, ta} and log(M+R) in the gate count)
-- statement:
--   There are universal $C_0,\kappa$ such that for all $n,\mathrm{nanc}$, $a>0$, $t\ge0$, $M,R\ge1$, a known function $\xi_A$, $\epsilon>0$ and a known $\Gamma\ge0$ there are a time grid $J=2^r$ and a circuit using (controlled) $U_A$ and its inverse, with at most $C_0\max\{1,ta\ell(1/\epsilon)\ell(ta\ell(1/\epsilon)/\epsilon)\}$ queries and at most $C_0\max\{1,ta\}(\ell(ta)+\ell(1/\epsilon)+\ell(g_t\Gamma)+\ell(M+R))^\kappa(1+\mathrm{nanc})$ additional gates ($g_t=\max\{t/a,t^2\}$), that for every $C^1$ coefficient $A$ with $\|A(s)\|\le a$, $\|A'(s)\|\le\Gamma$, $\mathrm{lognorm}(A(s))\le\xi_A(s)$ on $[0,t]$ and every $(a,\mathrm{nanc},0)$-block-encoding of $\sum_{j<J}|j\rangle\langle j|\otimes A(jt/J)/a$ is a block-encoding of $V_A(s)$ (B60) within $\epsilon$ (on the clock values $<M+R$).
--
--   Differences from the source:
--   - correction: O(ta × polylog(ta, 1/ϵ_hist, g_t max_s‖dA/ds‖)) gates → C₀ max{1, ta} (ℓ(ta) + ℓ(1/ϵ) + ℓ(g_tΓ) + ℓ(M+R))^κ (1 + nanc); reason: P3: with A ≡ 0, ξ_A ≡ 10/t, M = 1, R = 2ᵏ − 1, V_A(s) ≈ |R⟩⟨R|_clock ⊗ 1 separates one clock value from the others on all k clock qubits (Ω(k) gates), while the printed bound tends to 0 as t → 0 (DISPROOF.md)
--   - reading: ϵ_hist in (B64) → ϵ; reason: typo: Lemma 18 has only the tolerance ϵ
--   - reading: J ∈ O((t²/ϵ) max_s‖dA/ds‖) → J = 2^r chosen by the circuit; reason: R9: the grid must be fine enough; its size is part of the algorithm
--   - reading: O(ta log(1/ϵ) log(ta log(1/ϵ)/ϵ) (queries)) → C₀ · max{1, ta log(1/ϵ) log(ta log(1/ϵ)/ϵ) (queries)}; reason: R13: O-notation is about large values; one query is unavoidable when the bound falls below 1
--   - generalization: M ∼ max{a,b}t (Appendix B) → every M ≥ 1; reason: the gate bound carries ℓ(M+R)
--   - reading: (a, a, 0)-block-encoding → normalization a, nanc ancillas; reason: R8
--   - reading: gate counts that ignore the number of block-encoding ancilla qubits ('we will ignore the dependence on a', p. 17) → the gate bound carries a factor (1 + nanc); reason: R8b: the dropped ancilla dependence is at most linear (reflections on the ancilla register)
--   - reading: O(·), Ω(·) → one universal constant fixed before every parameter (n, nanc, t, a, b, c, d, ϵ, ξ, M, R, …); reason: R1: the asymptotic statements are uniform in all parameters
--   - reading: a ≥ ‖A(t)‖ (> 0) for time-dependent A → ‖A(s)‖ ≤ a for every s ∈ [0,t], with a > 0; reason: R10: the bound is uniform on [0,t]
--   - encoding: A′(s) appears in the bounds (A differentiable on [0,t]) → A is C¹ on [0,t] (entrywise), with derivative bound Γ (`TDCoeff`); reason: the standing assumption of Appendix B, p. 29
--   - encoding: W_A(t,s) = T̃ e^{∫_s^t A} (anti-time-ordered exponential, (B6), (B8)) → any family W with W(s,s) = 1 and ∂_t W(t,s) = W(t,s) A(t) on [0,T]² (`IsTransition`); reason: the ODE (B6) has exactly one solution for continuous A; quantifying over it is the same object
--   - encoding: the clock register |m⟩ (log₂(M+R) qubits) → ⌈log₂(M+R)⌉ qubits holding m in binary; prepared states must vanish on clock values ≥ M+R, block-encoded clock operators are compared on clock values < M+R (`PrepWithin`, `IsClockBlockEncoding`); reason: the paper's states and operators live on the M+R clock values
--   - reading: an unspecified quantum algorithm with queries to the oracles (and their inverses / controlled versions) → `OracleCircuit`: one- and two-qubit unitaries and oracle calls (forward, inverse or controlled, each counted as one query), started in |0…0⟩, measured in the computational basis with free classical post-processing; chosen from the public data before the instance and its oracles; reason: the paper uses the standard quantum query model without defining it (R5, R7); the circuit may not depend on the hidden matrices
--   - encoding: N×N complex matrices with N = 2ⁿ; block-encodings (⟨0|⊗1)U(|0⟩⊗1) with the ancilla register written first → operators on n-qubit labels `Bits n`; the ancillas of a block-encoding are its last wires (`topBlock`); reason: a fixed ordering of qubit registers; every source instance has exactly one counterpart
-- source:
--   Simon, Berry, Somma, Efficient quantum algorithm for linear matrix differential equations and applications to open quantum systems, arXiv:2605.16195v1, Lemma 18, p. 36

import Mathlib
import Definitions.hex_68.hex_da.Def_MatDiffQ_Basic
import Definitions.hex_2e.hex_43.Def_MatDiffQ_Circuit
import Definitions.hex_b3.hex_48.Def_MatDiffQ_TimeDep

open scoped Matrix

namespace MatDiffQ

/-- **Lemma 18** (Block-encoding of controlled time evolution operator (time-dependent);
arXiv:2605.16195v1, p. 36), **corrected: the gate count carries `max{1, ta}` and `log(M+R)`
for the clock register**. There are universal constants `C₀, κ` such that: for `a > 0`,
`t ≥ 0`, `M, R ≥ 1`, a known function `ξ_A`, `ϵ > 0` and a known derivative bound
`Γ ≥ max_s ‖A′(s)‖`, there is a circuit, with a time grid `J = 2^r` of its choice, using
controlled-`U_A` and its inverse, that for every `C¹` coefficient `A` with `max_s ‖A(s)‖ ≤ a`
and `log-norm(A(s)) ≤ ξ_A(s)`, and every `(a, nanc, 0)`-block-encoding `U_A` of
`∑_{j<J} |j⟩⟨j| ⊗ A(jt/J)/a`, is a block-encoding `U_{V_A(s)}` of
`V_A(s) = ∑_{m<R} |m⟩⟨m| ⊗ W_{Aξ}(t,0) + ∑_{m=R}^{M+R−1} |m⟩⟨m| ⊗ W_{Aξ}(t, t_{m+1−R})` (B60)
within `ϵ`, using `O(ta log(1/ϵ) log(ta log(1/ϵ)/ϵ))` queries and
`O(max{1, ta} polylog(ta, 1/ϵ, g_t Γ, M+R))` additional gates, `g_t = max{t/a, t²}`
(polylog as `(∑ ℓ)^κ`; queries `≥ 1` allowed; gate count with the factor `1 + nanc`). -/
theorem lemma_18 :
    ∃ C₀ κ : ℝ, 0 < C₀ ∧ 0 < κ ∧
      ∀ (n nanc : ℕ) (a t : ℝ) (M R : ℕ) (ξ : ℝ → ℝ) (ε Γ : ℝ),
        0 < a → 0 ≤ t → 1 ≤ M → 1 ≤ R → 0 < ε → 0 ≤ Γ →
        ∃ (r aV : ℕ) (gs : List (Gate Unit (fun _ => (n + r) + nanc)
            ((n + Nat.clog 2 (M + R)) + aV))),
          (queries gs () : ℝ) ≤
            C₀ * max 1 (t * a * ell (1 / ε) * ell (t * a * ell (1 / ε) / ε)) ∧
          (gateCount gs : ℝ) ≤
            C₀ * max 1 (t * a) *
              (ell (t * a) + ell (1 / ε) + ell (max (t / a) (t ^ 2) * Γ) + ell (M + R)) ^ κ *
                (1 + nanc) ∧
          ∀ (A : ℝ → Op n) (Wξ : ℝ → ℝ → Op n) (U : Op ((n + r) + nanc)),
            TDCoeff A t a Γ → (∀ s ∈ Set.Icc 0 t, LogNormLE (A s) (ξ s)) →
            IsTransition (fun s => A s - (ξ s : ℂ) • 1) t Wξ →
            IsBlockEncoding (k := n + r) (a := nanc) a 0 U (timeDiag A t) →
            IsClockBlockEncoding 1 ε (runMat (fun _ => U) gs) (VAT Wξ t M R) := by sorry

end MatDiffQ
