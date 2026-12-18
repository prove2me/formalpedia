-- Prove2me | Theorems.hex_73.hex_69.Thm_FullyConnectedAreaLaw_corollary_5
-- name    : FullyConnectedAreaLaw.corollary_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:28:20.603129+00:00
-- url     : https://prove2.me/theorems/7369cf1e-7254-53a8-bf3d-aa2bb6e3038f
-- title:
--   Corollary 5 — SR_{A|B}(Π_{≤z}Ω) ≤ C(z+d−1, d−1) in the uniform setting
-- statement:
--   Let $\psi\in(\mathbb C^d)^{\otimes n}$ be totally symmetric ($P_\pi\psi=\psi$ for all $\pi\in S_n$; by Lemma 4 the unique ground state of a uniform $H$ is), let $|0\rangle\in\mathbb C^d$ be a unit vector used as the reference state at every site, $M=\sum_iQ_i$ and $\Pi_{\le z}$ its projector onto at most $z$ deviations. For every $z\in\mathbb N$ and every bipartition $\Lambda=A\sqcup B$:
--   $$\mathrm{SR}_{A|B}(\Pi_{\le z}|\psi\rangle)\le\binom{z+d-1}{d-1}.$$
--
--   Differences from the source:
--   - generalization: |Ω⟩ the unique ground state of a uniform H (n > d) and |0⟩ its dominant local Schmidt vector → any totally symmetric vector ψ and any unit vector e (the same at every site), any n; reason: the proof uses only that Ω_{≤z} is symmetric and supported on at most z deviations from a fixed product reference; the ground state with its dominant vector is an instance (Lemma 4)
--   - reading: at most z deviations → z ∈ ℕ; reason: the binomial C(z+d−1, d−1) is the paper's for an integer cutoff
-- source:
--   D. Kim and T. Kuwahara, Quantum complexity and generalized area law in fully connected models, arXiv:2411.02140v3, Corollary 5, SI p. 21 (PDF 32)

import Mathlib
import Definitions.hex_7c.hex_06.Def_FullyConnectedAreaLaw_Basic
import Definitions.hex_0e.hex_b6.Def_FullyConnectedAreaLaw_Deviation
import Definitions.hex_13.hex_f3.Def_FullyConnectedAreaLaw_Symmetric

set_option autoImplicit false

open scoped BigOperators Matrix

noncomputable section

namespace FullyConnectedAreaLaw

open Classical

/-- **Corollary 5** (Schmidt rank of the low-deviation part). arXiv:2411.02140v3, Corollary 5,
SI p. 21 (PDF 32).

Let `ψ` be totally symmetric (`P_π ψ = ψ` for all `π`; by Lemma 4 the unique ground state of a
uniform `H` is), `e ∈ ℂ^d` a unit vector used as the reference `|0⟩` at every site, `M = Σ_i Q_i`
and `Π_{≤z}` its projector onto at most `z` deviations. For every `z ∈ ℕ` and every bipartition
`Λ = A ⊔ B`: `SR_{A|B}(Π_{≤z}ψ) ≤ C(z + d − 1, d − 1)`. -/
theorem corollary_5 {n d : ℕ} (ψ : Vec n d) (hsym : ∀ π : Equiv.Perm (Fin n), permOp π *ᵥ ψ = ψ)
    (e : Fin d → ℂ) (he : vnorm e = 1) (z : ℕ) (A : Finset (Fin n)) :
    schmidtRank (piLe (fun _ => e) z *ᵥ ψ) A ≤ Nat.choose (z + d - 1) (d - 1) := by sorry

end FullyConnectedAreaLaw
