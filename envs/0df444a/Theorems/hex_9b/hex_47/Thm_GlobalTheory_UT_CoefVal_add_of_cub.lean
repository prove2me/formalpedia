-- Prove2me | Theorems.hex_9b.hex_47.Thm_GlobalTheory_UT_CoefVal_add_of_cub
-- name    : GlobalTheory.UT.CoefVal.add_of_cub
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T09:03:37.371805+00:00
-- url     : https://prove2.me/theorems/9b472163-4107-4023-9c55-450883ec5cb0
-- title:
--   Coef Val: add of cub
-- statement:
--   The Coef Val construction uses the add of cub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/ValuationsTorusPointsFramesFamilyTerms.lean#L58-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/ValuationsTorusPointsFramesFamilyTerms.lean#L58-L74

import Mathlib
import Definitions.hex_ef.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsZeroGt
import Definitions.hex_3d.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DataRigidSt
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_e7.hex_30.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ThetaVV
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_5e.hex_b4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_VRatioGtStatement
import Definitions.hex_0c.hex_1a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ValuationMultiplicationInvariance
import Definitions.hex_5e.hex_7e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PeriodicValuation
import Definitions.hex_17.hex_14.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBC
import Definitions.hex_9c.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_TXFrame
import Definitions.hex_ae.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_AllDV
import Definitions.hex_8d.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsGenV
import Definitions.hex_6e.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_FiniteSublevel
import Definitions.hex_82.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ValuationsTorusPointsFramesFamilyTerms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT
noncomputable section
open GlobalTheory GlobalTheory.UT GlobalTheory.UT.CoefVal
open TWM TWO CoefBasic
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] {ϖ : V} {hϖ : Irreducible ϖ}
  {D : DegData V (maximalIdeal V)}
  {F : Type} [Field F] [Algebra (FractionRing V) F] {v : AddValuation F (WithTop ℚ)} {hv : ValOver ϖ F v}

theorem GlobalTheory.UT.CoefVal.add_of_cub {g g' g'' : GtPtF D.toPre F} {χ χ' χ'' : D.toPre.X} {x x' y : TF (R := V) F ⟶ D.toPre.P.A}
    {r r' r'' : ℚ} (a : GenV hϖ hv (g.s χ) r) (a' : GenV hϖ hv (g'.s χ') r') (a'' : GenV hϖ hv (g''.s χ'') r'')
    (hσ : ∀ (U : Type) [CommGroup U] (h : ((TF (R := V) F).left ⟶ D.toPre.P.A.left) → U),
      (∏ i, h (DegPre.gtφ D.toPre F g''.b χ'' i) ^ DegPre.gtε i) * (h (x * x' * y).left * (h (x * x').left)⁻¹ *
        (h (x * y).left)⁻¹ * (h (x' * y).left)⁻¹ * h x.left * h x'.left * h y.left *
        (h (1 : TF (R := V) F ⟶ D.toPre.P.A).left)⁻¹) =
      (∏ i, h (DegPre.gtφ D.toPre F g.b χ i) ^ DegPre.gtε i) * ∏ i, h (DegPre.gtφ D.toPre F g'.b χ' i) ^ DegPre.gtε i)
    (hf : ∀ z J, Good D.toPre.P.L z J → val (g''.s χ'') (𝟙 _) z J * th D.toPre z J x x' y =
      val (g.s χ) (𝟙 _) z J * val (g'.s χ') (𝟙 _) z J) : r'' = r + r' := by sorry
