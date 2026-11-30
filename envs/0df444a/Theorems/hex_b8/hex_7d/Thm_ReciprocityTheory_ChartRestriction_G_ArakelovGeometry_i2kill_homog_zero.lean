-- Prove2me | Theorems.hex_b8.hex_7d.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_i2kill_homog_zero
-- name    : ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.i2kill_homog_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-25T10:10:58.830684+00:00
-- url     : https://prove2.me/theorems/b87d6754-289a-41be-afae-23c9da37e818
-- title:
--   Arakelov Geometry: i2kill homog zero
-- statement:
--   The Arakelov Geometry construction uses the i2kill homog zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/ArakelovGeometry/TwoLeKrullDimOfRelevantPrime.lean#L89-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/ArakelovGeometry/TwoLeKrullDimOfRelevantPrime.lean#L89-L103

import Definitions.hex_22.hex_98.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_CardPieceIrrelevantIdeal
import Definitions.hex_f9.hex_fe.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_LengthCokerEqKerAddDimOneOrderSum
import Definitions.hex_1c.hex_40.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_TwoLeKrullDimOfRelevantPrime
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
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.i2kill_homog_zero {s : MRing ι} {a : K → ℕ} (hs : IsMultiHomog s a) {k : K}
    (hk : a k = 0) : i2kill k s = s := by sorry
