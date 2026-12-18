-- Prove2me | Theorems.hex_54.hex_4a.Thm_NSWUGHard_Red_yes_struct
-- name    : NSWUGHard.Red.yes_struct
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T05:03:23.202244+00:00
-- url     : https://prove2.me/theorems/544a4900-9ded-5f10-81a9-009862e254c1
-- title:
--   YES case of the reduction of Theorem 4.1
-- statement:
--   Let $L$ be a left- and right-regular unique games instance with $R\ge1$ labels and at least one edge, $0<\varepsilon<1$, $\delta\ge0$, and suppose some $A'\subseteq A$ with $|A'|\ge(1-\delta)|A|$ and a labeling satisfy every edge at $A'$. Then the reduction instance has an allocation in which every large good of $a$ goes to an agent $(a,x)$, no agent gets two large goods, large-good recipients get nothing else, and every other agent has utility at least
--   $$\frac{1-\varepsilon}{|A|\,3^{R-1}}$$
--   (for any value of the large goods).
--
--   This is the YES case of the proof of Theorem 4.1.
-- source:
--   arXiv:2605.27098v2 (Viswanathan, Improved Hardness Results for Nash Social Welfare, Budgeted Allocation and GAP via the Unique Games Conjecture), proof of Theorem 4.1, YES Case, pp. 15–17

import Mathlib
import Definitions.hex_ae.hex_83.Def_NSWUGHard_Reduction

noncomputable section
open Classical

namespace NSWUGHard.Red

/-- YES case of the reduction of Theorem 4.1 on the structured instance: from a labeling satisfying
all edges at `A'`, `|A'| ≥ (1−δ)|A|`, the dictator allocation gives every large good to an agent of
its group, at most one large good to each agent and nothing else to large-good recipients, and
utility at least `(1 − ε)/(|A| 3^{R−1})` to every other agent. -/
theorem yes_struct (L : UGInstance) (hR : 0 < L.R) (hreg : L.IsBiregular) (hE : L.E.Nonempty)
    (ε δ : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) (hδ : 0 ≤ δ) (hYes : L.Yes δ) :
    ∃ X : Allocation L.RAgent (L.RGood δ),
      (∀ g : L.LargeGood, ∃ x, X (Sum.inr (Sum.inl g)) = some (g.1, x)) ∧
      (∀ (u : L.RAgent) (g g' : L.LargeGood), X (Sum.inr (Sum.inl g)) = some u →
        X (Sum.inr (Sum.inl g')) = some u → g = g') ∧
      (∀ (u : L.RAgent) (g : L.RGood δ), L.OwnLargeRecipient X u → X g = some u →
        ∃ lg : L.LargeGood, g = Sum.inr (Sum.inl lg)) ∧
      (∀ u : L.RAgent, ¬ L.OwnLargeRecipient X u → ∀ largeVal : ℝ,
        (1 - ε) / ((L.nA : ℝ) * 3 ^ (L.R - 1)) ≤ bundleValue (L.redVal ε δ largeVal) X u) := by
  sorry

end NSWUGHard.Red
