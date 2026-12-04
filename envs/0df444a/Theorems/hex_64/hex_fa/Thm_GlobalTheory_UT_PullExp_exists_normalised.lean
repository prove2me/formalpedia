-- Prove2me | Theorems.hex_64.hex_fa.Thm_GlobalTheory_UT_PullExp_exists_normalised
-- name    : GlobalTheory.UT.PullExp.exists_normalised
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T08:17:33.674723+00:00
-- url     : https://prove2.me/theorems/64fa2c02-f5ba-5d1e-ab1a-7af82ddd2d51
-- title:
--   Pull Exp: exists normalised
-- statement:
--   The Pull Exp construction uses the exists normalised property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/ExpansionPullbackSectionEndomorphism.lean#L128-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/ExpansionPullbackSectionEndomorphism.lean#L128-L144

import Mathlib
import Definitions.hex_ef.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsZeroGt
import Definitions.hex_3d.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DataRigidSt
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_e7.hex_30.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ThetaVV
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_9c.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_TXFrame
import Definitions.hex_2e.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsFrameRatio
import Definitions.hex_16.hex_02.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_DescentPowerIsoEndomorphismAbelianPartUniformizaStatement
import Definitions.hex_94.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExpansionBijectiveOverFields
import Definitions.hex_60.hex_17.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SecEqZeroAndHomEqOfThickenings
import Definitions.hex_06.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_PGAppEqZeroIff
import Definitions.hex_fe.hex_67.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsSchemeTheoreticallyDominantSpecOfInjective
import Definitions.hex_7c.hex_80.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_WeightedChartPullback_WeightIndep
import Definitions.hex_79.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_PullbackSectionEndomorphismExpansionStatement
import Definitions.hex_88.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TwistThroughIsoStatement
import Definitions.hex_bd.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ProdSumReindex
import Definitions.hex_b9.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExpansionPullbackSectionEndomorphism
import Theorems.hex_d1.hex_20.Thm_GlobalTheory_AbTriv_exists_normalised
import Theorems.hex_b3.hex_30.Thm_GlobalTheory_NormTheta_exists_normalised
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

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
open GlobalTheory GlobalTheory.UT GlobalTheory.UT.PullExp
open GlobalTheory.FieldBaseChange
variable {S : Scheme.{0}} {G : Over S} [GrpObj G] {L : LB G.left}

theorem GlobalTheory.UT.PullExp.exists_normalised (hL : L.IsLB) (a : G ⟶ G) [IsMonHom a] (k' k : ℤ)
    (β : LB.Gen (LB.LinComb L (K := Fin 2) ![𝟙 _, a.left] ![k', -k])) (hβ : β.IsGen) :
    ∃ ν : LB.Gen (LB.LinComb L (K := Fin 3) ![𝟙 _, a.left, (1 : G ⟶ G).left] ![k', -k, k - k']), ν.IsGen ∧
      LB.Gen.Corr L _ _ _ _ (LB.pullGen L _ _ ν (eSec G)) (LB.oneGen L) := by sorry
