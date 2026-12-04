-- Prove2me | Theorems.hex_5d.hex_4e.Thm_ReciprocityTheory_ChartRestriction_G_DVR_hr_prB_app_injective
-- name    : ReciprocityTheory.ChartRestriction.G.DVR.hr_prB_app_injective
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:02:24.665612+00:00
-- url     : https://prove2.me/theorems/5d4ebd14-7e96-5d34-b5d9-80719978a0b8
-- title:
--   DVR: hr pr B app injective
-- statement:
--   The DVR construction uses the hr pr B app injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/DiscreteValuationRings/HrelPf.lean#L52-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/DiscreteValuationRings/HrelPf.lean#L52-L68

import Definitions.hex_7c.hex_62.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExpandsAtScale
import Definitions.hex_27.hex_53.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_RValuePf
import Definitions.hex_9f.hex_45.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdNeg
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_7b.hex_56.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdScalB
import Definitions.hex_bd.hex_39.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_HrelPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.DVR
open ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor IsLocalRing
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] (D : DegData V (maximalIdeal V))

theorem ReciprocityTheory.ChartRestriction.G.DVR.hr_prB_app_injective (W : D.toPre.P.A.left.Opens) :
    Function.Injective ((DegPre.prB D.toPre (FractionRing V)).left.app W).hom := by sorry
