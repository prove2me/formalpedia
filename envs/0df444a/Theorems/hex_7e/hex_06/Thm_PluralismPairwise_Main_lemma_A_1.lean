-- Prove2me | Theorems.hex_7e.hex_06.Thm_PluralismPairwise_Main_lemma_A_1
-- name    : PluralismPairwise.Main.lemma_A_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:42:29.248013+00:00
-- url     : https://prove2.me/theorems/7e0648f5-a977-54e4-959c-af9a1a268810
-- title:
--   Lemma A.1 — decisiveness of a perfectly separable model
-- statement:
--   If at a query each priority $j$ has a projection gap $\delta_j$ independent of the background rule and the rule aggregator is unanimous, then $s^+-s^-=\sum_j\omega_j\delta_j$.
--
--   Differences from the source:
--   - generalization: the source assumes a globally perfectly separable model → Lean assumes exactly the constant-gap property needed at the fixed query; reason: every source model supplies this local premise
-- source:
--   arXiv:2607.02672v2, Lemma A.1, p. 40 (PDF 41)

import Definitions.hex_2a.hex_a6.Def_PluralismPairwise_Main_Core

namespace PluralismPairwise.Main

/-- arXiv:2607.02672v2, Lemma A.1, p. 40 (PDF 41). -/
theorem lemma_A_1 {X : Type*} [Fintype X] [DecidableEq X] {Y : X → Type*} [∀ x, Fintype (Y x)]
    {I : Type*} [Fintype I] (phi : RuleAggregator (Rule X Y))
    (hunanimous : Unanimous phi) (M : PriorityModel I (Rule X Y))
    (hmodel : IsPriorityModel M) (hnorm : IsNormalized M)
    (q : Query X Y) (delta : I → ℝ)
    (hgap : ∀ j F, gap M j F q = delta j) :
    decisiveness phi M q = ∑ j, M.weight j * delta j := by sorry

end PluralismPairwise.Main
