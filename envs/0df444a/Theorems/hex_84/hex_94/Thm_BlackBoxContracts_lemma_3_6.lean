-- Prove2me | Theorems.hex_84.hex_94.Thm_BlackBoxContracts_lemma_3_6
-- name    : BlackBoxContracts.lemma_3_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:37:14.775357+00:00
-- url     : https://prove2.me/theorems/849480ca-02e6-5408-8a28-4c277a405025
-- title:
--   Lemma 3.6 (Scaling-for-Robustness Lemma) — every CCE of γα + ε⃗ has E[f] ≥ ½(1 − 1/γ)E_D[f] for D dropout-stable w.r.t. α
-- statement:
--   Let $f\ge0$ be normalized and submodular, $c_j\ge0$, $\alpha\ge0$, $\varepsilon>0$, $\gamma>1$, and $D$ dropout-stable with respect to $\alpha$. Every CCE $D^\dagger$ of the share vector $\gamma\alpha+\vec\varepsilon$ satisfies $\mathbb E_{S^\dagger\sim D^\dagger}[f(S^\dagger)]\ge\frac12(1-\frac1\gamma)\,\mathbb E_{S\sim D}[f(S)]$.
--
--   Differences from the source:
--   - generalization: α a contract (α ∈ [0,1]^n) → any share vector with α_i ≥ 0; reason: the proof never uses α_i ≤ 1; every contract is such a vector, so the statement specializes to the paper's
--   - encoding: standing assumption f monotone (p. 9) → not repeated; f ≥ 0 and f(∅) = 0 are hypotheses; reason: the printed submodularity (any j ∈ A) implies monotonicity
--   - encoding: agents [n] and actions A = [m] → finite types ι, T with owner : T → ι (Fin n, Fin m in the algorithmic part); reason: relabeling; same instances
-- source:
--   arXiv:2511.19358v1, Lemma 3.6 (Scaling-for-Robustness Lemma), p. 17

import Mathlib
import Definitions.hex_8f.hex_de.Def_BlackBoxContracts_Model
import Definitions.hex_49.hex_f8.Def_BlackBoxContracts_RewardClasses

set_option autoImplicit false

namespace BlackBoxContracts

/-- **Lemma 3.6 (Scaling-for-Robustness Lemma)** (arXiv:2511.19358v1, p. 17). Suppose `f` is
submodular. Let `ε > 0`, `ε⃗ = (ε, …, ε)`, `γ > 1`, and let `D` be dropout-stable with respect to `α`.
Then every coarse correlated equilibrium `D†` with respect to `γα + ε⃗` satisfies
`E_{S†∼D†}[f(S†)] ≥ (1/2)(1 − 1/γ) E_{S∼D}[f(S)]`.

Standing assumptions: `f ≥ 0`, `f(∅) = 0` (monotonicity follows from the printed submodularity),
additive costs `c_j ≥ 0`. `α` is any non-negative share vector (`γα_i + ε` may exceed `1`). -/
theorem lemma_3_6 {ι T : Type*} [Fintype ι] [DecidableEq ι] [Fintype T] [DecidableEq T]
    (owner : T → ι) (f : Finset T → ℝ) (c : T → ℝ) (α : ι → ℝ) (ε γ : ℝ)
    (D D' : PMF (Finset T))
    (hf0 : IsNonneg f) (hfn : IsNormalized f) (hsub : IsSubmodular f) (hc : ∀ j, 0 ≤ c j)
    (hα : ∀ i, 0 ≤ α i) (hε : 0 < ε) (hγ : 1 < γ)
    (hD : (Model.additive owner f c).IsDropoutStable α D)
    (hD' : (Model.additive owner f c).IsCCE (fun i => γ * α i + ε) D') :
    (1 / 2) * (1 - 1 / γ) * expect D f ≤ expect D' f := by sorry

end BlackBoxContracts
