-- Prove2me | Theorems.hex_52.hex_63.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_card_filter_lt_add_gt
-- name    : ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.card_filter_lt_add_gt
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T06:12:32.293389+00:00
-- url     : https://prove2.me/theorems/526368d1-0d03-421a-94e8-91a41650dad6
-- title:
--   Arakelov Geometry: card filter lt add gt
-- statement:
--   The Arakelov Geometry construction uses the card filter lt add gt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/ArakelovGeometry/AbsProdSubProdSubLinLe.lean#L17-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/ArakelovGeometry/AbsProdSubProdSubLinLe.lean#L17-L26

import Definitions.hex_09.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_SupportSubsetMonoBox
import Definitions.hex_a7.hex_7e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_AbsProdSubProdSubLinLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
open ReciprocityTheory.ChartRestriction.G.Geo MvPolynomial

theorem ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.card_filter_lt_add_gt {α : Type*} [LinearOrder α] (s : Finset α) {i : α} (hi : i ∈ s) :
    (s.filter (· < i)).card + (s.filter (i < ·)).card ≤ s.card - 1 := by sorry
