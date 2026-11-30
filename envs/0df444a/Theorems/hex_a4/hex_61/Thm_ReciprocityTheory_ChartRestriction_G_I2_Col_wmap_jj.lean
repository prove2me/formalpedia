-- Prove2me | Theorems.hex_a4.hex_61.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_wmap_jj
-- name    : ReciprocityTheory.ChartRestriction.G.I2.Col.wmap_jj
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T16:54:01.17488+00:00
-- url     : https://prove2.me/theorems/a461f041-90f2-4cc5-8529-67d2ba5c3545
-- title:
--   Col: wmap jj
-- statement:
--   The Col construction uses the wmap jj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/SquareIntegrability/SecondProjectionOrthogonalComplement.lean#L224-L226
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/SquareIntegrability/SecondProjectionOrthogonalComplement.lean#L224-L226

import Definitions.hex_e6.hex_69.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_SplitA
import Definitions.hex_0b.hex_41.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_SecondProjectionOrthogonalComplement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.I2
open Complex
open scoped InnerProductSpace
noncomputable section
open ReciprocityTheory.ChartRestriction.G.I2.Col
variable {ι : Type} [Fintype ι]
variable (K : Submodule ℝ (EuclideanSpace ℂ ι))

theorem ReciprocityTheory.ChartRestriction.G.I2.Col.wmap_jj (t : EuclideanSpace ℂ (Fin (gB K))) : wmap K (jj K t) = t := by sorry
