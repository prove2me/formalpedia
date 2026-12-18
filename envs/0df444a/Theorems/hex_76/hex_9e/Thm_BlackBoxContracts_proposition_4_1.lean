-- Prove2me | Theorems.hex_76.hex_9e.Thm_BlackBoxContracts_proposition_4_1
-- name    : BlackBoxContracts.proposition_4_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:37:32.140179+00:00
-- url     : https://prove2.me/theorems/769ecb8c-067c-530e-a832-85b6ce3a9f38
-- title:
--   Proposition 4.1 (Subadditive Rewards) — a binary-action subadditive instance whose best MNE beats every PNE by a factor 2√n/117
-- statement:
--   For every $n\ge1$, the binary-action instance of Table 2 ($2n+2$ agents) has a non-negative, normalized, monotone, subadditive reward and non-negative costs; some contract $\alpha$ has an MNE $D$ with $u_P(D,\alpha)\ge\frac{2\sqrt n}{117}u_P(S,\alpha')$ for every contract $\alpha'$ and every PNE $S$ of $\alpha'$; and some PNE under some contract has positive principal utility.
--
--   Differences from the source:
--   - reading: a gap Ω(√n) between the best MNE and the best PNE → for every n ≥ 1 one MNE beats every PNE under every contract by the factor 2√n/117, and some PNE has positive utility; reason: 2/117 = (1/9)/(13/2) from Claims 4.4 and 4.3; n is the construction parameter (2n + 2 agents)
--   - generalization: there exists an instance → the proof's instance (Table 2, costs 0, 0, 2/(3n)), named explicitly, with all claimed properties; reason: a statement about the named instance implies the existence statement
--   - encoding: agents {x, y} ∪ [2n], one action each → Agents2 n = Fin 2 ⊕ Fin (2n), x = inl 0, y = inl 1, j ∈ [2n] as inr (j − 1), owner = id; [n] = first n elements of [2n]; reason: relabeling; same instance
-- source:
--   arXiv:2511.19358v1, Proposition 4.1 (Subadditive Rewards), p. 19

import Mathlib
import Definitions.hex_8f.hex_de.Def_BlackBoxContracts_Model
import Definitions.hex_49.hex_f8.Def_BlackBoxContracts_RewardClasses
import Definitions.hex_53.hex_fd.Def_BlackBoxContracts_Instances

set_option autoImplicit false

namespace BlackBoxContracts

/-- **Proposition 4.1 (Subadditive Rewards)** (arXiv:2511.19358v1, p. 19). There exists a
binary-action instance with a subadditive reward function in which the gap between the principal's
utility under the best MNE and under the best PNE is `Ω(√n)`.

For every `n ≥ 1`, the instance of the proof (agents `{x, y} ∪ [2n]`, one action each, reward of
Table 2, costs `0, 0` and `2/(3n)`) has a non-negative, normalized, monotone and subadditive reward and
non-negative costs; some contract `α` has an MNE `D` whose principal utility is at least
`(2√n/117)` times the principal utility of every PNE under every contract; and some PNE under some
contract has positive principal utility. (`2/117 = (1/9)/(13/2)`, from Claims 4.4 and 4.3.) -/
theorem proposition_4_1 (n : ℕ) (hn : 1 ≤ n) :
    IsNonneg (table2Reward n) ∧ IsNormalized (table2Reward n) ∧ IsMonotone (table2Reward n) ∧
    IsSubadditive (table2Reward n) ∧ (∀ j, 0 ≤ table2Cost n j) ∧
    (∃ (α : Agents2 n → ℝ) (D : PMF (Finset (Agents2 n))), IsContract α ∧ (table2Model n).IsMNE α D ∧
      ∀ (α' : Agents2 n → ℝ) (S : Finset (Agents2 n)), IsContract α' → (table2Model n).IsPNE α' S →
        (2 * Real.sqrt n / 117) * (table2Model n).principalUtil α' S ≤ (table2Model n).principalUtilD α D) ∧
    (∃ (α' : Agents2 n → ℝ) (S : Finset (Agents2 n)), IsContract α' ∧ (table2Model n).IsPNE α' S ∧
      0 < (table2Model n).principalUtil α' S) := by sorry

end BlackBoxContracts
