-- Prove2me | Theorems.hex_5e.hex_4b.Thm_BlackBoxContracts_theorem_5_1
-- name    : BlackBoxContracts.theorem_5_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:36:12.841404+00:00
-- url     : https://prove2.me/theorems/5e4bf97e-ea45-53d0-bffc-01a453adde98
-- title:
--   Theorem 5.1 (Supermodular Rewards, Binary Actions) (corrected: supermodular with j ∉ S') — no gap between the best CCE and the best PNE
-- statement:
--   Binary actions; $f\ge0$ normalized, monotone and supermodular; $c_j\ge0$. (1) For every contract $\alpha$ and every CCE $D$ of $\alpha$ there are a contract $\alpha'$ and a PNE $S'$ of $\alpha'$ with $u_P(S',\alpha')\ge u_P(D,\alpha)$. (2) $\sup\{u_P(D,\alpha):\alpha\text{ contract},\ D\text{ CCE of }\alpha\}=\sup\{u_P(S,\alpha):\alpha\text{ contract},\ S\text{ PNE of }\alpha\}$.
--
--   Differences from the source:
--   - reading: the theorem's sentence names no reward class → supermodular rewards; reason: the theorem's title, Section 5 'Supermodular Rewards' and the introduction (p. 6)
--   - correction: supermodular: f(j | S) ≤ f(j | S') for S ⊆ S' and any j ∈ A (p. 12) → the same inequality for every j ∉ S' (IsSupermodular); reason: with j ∈ S' ∖ S the printed version forces f(j | S) ≤ 0, so a monotone f would be constant; Table 5 (p. 23), which the paper calls supermodular, violates it (f(2 | ∅) = 1 > f(2 | {1,2}) = 0); j ∉ S' is the standard definition the proofs use (p. 21: f(i | S ∖ {i}) ≤ f(i | S' ∖ {i}))
--   - reading: no gap between the principal's utility under the best CCE and the best PNE → every contract and CCE are matched by a contract and a PNE with at least the same principal utility, and the two suprema (over contracts) are equal; reason: the proof gives the pointwise form; the equality of suprema is the literal statement (both sets are nonempty and bounded above by f(A))
--   - encoding: binary actions (|A_i| = 1 for every agent) → owner : T → ι bijective; reason: same instances
--   - encoding: agents [n] and actions A = [m] → finite types ι, T with owner : T → ι (Fin n, Fin m in the algorithmic part); reason: relabeling; same instances
-- source:
--   arXiv:2511.19358v1, Theorem 5.1 (Supermodular Rewards, Binary Actions), p. 21

import Mathlib
import Definitions.hex_8f.hex_de.Def_BlackBoxContracts_Model
import Definitions.hex_49.hex_f8.Def_BlackBoxContracts_RewardClasses

set_option autoImplicit false

namespace BlackBoxContracts

/-- **Theorem 5.1 (Supermodular Rewards, Binary Actions)** (arXiv:2511.19358v1, p. 21). There exists
no gap between the principal's utility under the best CCE and the best PNE in binary-action settings.

Binary actions: `owner` is a bijection (every agent owns exactly one action). The reward is
non-negative, normalized, monotone and supermodular (Section 5; `j ∉ S'` in the definition), costs are
non-negative. Two conjuncts:
1. every contract `α` and CCE `D` of `α` are matched by a contract `α'` and a PNE `S'` of `α'` with
   `u_P(S', α') ≥ u_P(D, α)`;
2. the best values agree: `sup {u_P(D, α) : α contract, D CCE of α} =
   sup {u_P(S, α) : α contract, S PNE of α}`. -/
theorem theorem_5_1 {ι T : Type*} [Fintype ι] [DecidableEq ι] [Fintype T] [DecidableEq T]
    (owner : T → ι) (f : Finset T → ℝ) (c : T → ℝ) (hbin : Function.Bijective owner)
    (hf0 : IsNonneg f) (hfn : IsNormalized f) (hmono : IsMonotone f) (hsup : IsSupermodular f)
    (hc : ∀ j, 0 ≤ c j) :
    (∀ (α : ι → ℝ) (D : PMF (Finset T)), IsContract α → (Model.additive owner f c).IsCCE α D →
      ∃ (α' : ι → ℝ) (S' : Finset T), IsContract α' ∧ (Model.additive owner f c).IsPNE α' S' ∧
        (Model.additive owner f c).principalUtilD α D ≤ (Model.additive owner f c).principalUtil α' S') ∧
    sSup {u : ℝ | ∃ (α : ι → ℝ) (D : PMF (Finset T)), IsContract α ∧
        (Model.additive owner f c).IsCCE α D ∧ u = (Model.additive owner f c).principalUtilD α D} =
      sSup {u : ℝ | ∃ (α : ι → ℝ) (S : Finset T), IsContract α ∧
        (Model.additive owner f c).IsPNE α S ∧ u = (Model.additive owner f c).principalUtil α S} := by sorry

end BlackBoxContracts
