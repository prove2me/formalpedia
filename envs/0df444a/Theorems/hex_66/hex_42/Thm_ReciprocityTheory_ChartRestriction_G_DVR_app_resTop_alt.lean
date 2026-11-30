-- Prove2me | Theorems.hex_66.hex_42.Thm_ReciprocityTheory_ChartRestriction_G_DVR_app_resTop_alt
-- name    : ReciprocityTheory.ChartRestriction.G.DVR.app_resTop_alt
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-25T15:00:15.585812+00:00
-- url     : https://prove2.me/theorems/664224d6-d229-577e-bdb1-71ed64c19d94
-- title:
--   DVR: app res Top alt
-- statement:
--   The DVR construction uses the app res Top alt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/DiscreteValuationRings/ExpandsAtScale.lean#L266-L267
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/DiscreteValuationRings/ExpandsAtScale.lean#L266-L267

import Definitions.hex_54.hex_93.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PullGen
import Definitions.hex_4b.hex_12.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_RValue
import Definitions.hex_4d.hex_a7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PullExp
import Definitions.hex_7c.hex_62.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExpandsAtScale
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
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out IsLocalRing
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
variable {G : Over (Spec (CommRingCat.of V))}

theorem ReciprocityTheory.ChartRestriction.G.DVR.app_resTop_alt {Y Z : Scheme.{0}} (φ : Y ⟶ Z) {U : Z.Opens} {W : Y.Opens} (w : W ≤ φ ⁻¹ᵁ U) (c : Γ(Z, ⊤)) :
    rs w ((φ.app U).hom (resTop U c)) = resTop W (φ.appTop.hom c) := by sorry
