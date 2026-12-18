-- Prove2me | Theorems.hex_5a.hex_15.Thm_BlackBoxContracts_lemma_C_1
-- name    : BlackBoxContracts.lemma_C_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:37:13.618694+00:00
-- url     : https://prove2.me/theorems/5a150326-1ef2-5e61-af29-45a4ff271c56
-- title:
--   Lemma C.1 (Scaling-for-Existence Lemma for Subadditive) — scaling one agent's share by γ gives a PNE with f(S') ≥ (1 − 1/γ)E[f(S_i)]
-- statement:
--   Let $f\ge0$ be normalized, monotone and subadditive, $c_j\ge0$, $\alpha\ge0$, and $D$ dropout-stable with respect to $\alpha$. For an agent $i$ and $\gamma>1$ let $\alpha'_i=\gamma\alpha_i$ and $\alpha'_{i'}=0$ for $i'\ne i$. Then some PNE $S'$ of $\alpha'$ satisfies $f(S')\ge(1-1/\gamma)\,\mathbb E_{S\sim D}[f(S_i)]$.
--
--   Differences from the source:
--   - reading: 'for any set of i ∈ N' → for any agent i; reason: the definition of α' and the proof fix one agent i
--   - generalization: α a contract (α ∈ [0,1]^n) → any share vector with α_i ≥ 0; reason: the proof never uses α_i ≤ 1; every contract is such a vector, so the statement specializes to the paper's
--   - encoding: agents [n] and actions A = [m] → finite types ι, T with owner : T → ι (Fin n, Fin m in the algorithmic part); reason: relabeling; same instances
-- source:
--   arXiv:2511.19358v1, Lemma C.1 (Scaling-for-Existence Lemma for Subadditive), p. 30

import Mathlib
import Definitions.hex_8f.hex_de.Def_BlackBoxContracts_Model
import Definitions.hex_49.hex_f8.Def_BlackBoxContracts_RewardClasses

set_option autoImplicit false

namespace BlackBoxContracts

/-- **Lemma C.1 (Scaling-for-Existence Lemma for Subadditive)** (arXiv:2511.19358v1, p. 30).
Suppose `f` is subadditive. Let `D` be dropout-stable with respect to `α`. For any agent `i ∈ N` and
`γ > 1`, let `α'_i = γ α_i` and `α'_{i'} = 0` for `i' ≠ i`. Then there is a pure Nash equilibrium `S'`
of `α'` with `f(S') ≥ (1 − 1/γ) E_{S∼D}[f(S_i)]`.

Standing assumptions: `f ≥ 0`, `f(∅) = 0`, `f` monotone, additive costs `c_j ≥ 0`; `α` is any
non-negative share vector. -/
theorem lemma_C_1 {ι T : Type*} [Fintype ι] [DecidableEq ι] [Fintype T] [DecidableEq T]
    (owner : T → ι) (f : Finset T → ℝ) (c : T → ℝ) (α : ι → ℝ) (D : PMF (Finset T))
    (i : ι) (γ : ℝ)
    (hf0 : IsNonneg f) (hfn : IsNormalized f) (hmono : IsMonotone f) (hsa : IsSubadditive f)
    (hc : ∀ j, 0 ≤ c j) (hα : ∀ i, 0 ≤ α i)
    (hD : (Model.additive owner f c).IsDropoutStable α D) (hγ : 1 < γ) :
    ∃ S' : Finset T,
      (Model.additive owner f c).IsPNE (fun j => if j = i then γ * α i else 0) S' ∧
      (1 - 1 / γ) * expect D (fun S => f ((Model.additive owner f c).own S i)) ≤ f S' := by sorry

end BlackBoxContracts
