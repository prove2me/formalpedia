-- Prove2me | Theorems.hex_7c.hex_52.Thm_GlobalTheory_GenSpread_comp_linComb
-- name    : GlobalTheory.GenSpread.comp_linComb
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T11:02:05.831468+00:00
-- url     : https://prove2.me/theorems/7c5217b1-d0fb-5714-b7a7-ce8916dd3ded
-- title:
--   Gen Spread: comp lin Comb
-- statement:
--   The Gen Spread construction uses the comp lin Comb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/IsFractionRingOfForallDiv.lean#L68-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/IsFractionRingOfForallDiv.lean#L68-L72

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_17.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_RigGen
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_08.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsProjectiveModel
import Definitions.hex_be.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsAbelianSchemeOfIsGrpPullback
import Definitions.hex_5f.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSmoothOfRelativeDimensionSpreadFromGenericStatement
import Definitions.hex_00.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsGeometricallyConnectedAwayOfGenericFibreStatement
import Definitions.hex_82.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsGroupLawSmoothProperModelOfGenericStatement
import Definitions.hex_50.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_LineBundleSpreadsOutFromGenericFibreProperStatement
import Definitions.hex_37.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsRigidificationSpreadFromGenericFibreStatement
import Definitions.hex_d5.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSymmetricSpreadOutLineBundleAbelianSchemeStatement
import Definitions.hex_92.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ClosedImmersionGenericUnitLocusStatement
import Definitions.hex_7a.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsKernelPolarisationTrivialSpreadLocalisatioStatement
import Definitions.hex_3e.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSymmetryHypothesisSpreadFromGenericFibreStatement
import Definitions.hex_86.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPointIndependenceSpreadToGeometricFibresStatement
import Definitions.hex_ed.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsLevelStructureOfGenericOfFibrewiseIndepStatement
import Definitions.hex_cd.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsFractionRingOfForallDiv
import Theorems.hex_3a.hex_35.Thm_GlobalTheory_OddDescent_comp_linComb
import Theorems.hex_84.hex_07.Thm_P2M_GlobalTheory_exists_baseChange_surjective_of_dense__a932f7bbd364
import Theorems.hex_b7.hex_f0.Thm_P2M_GlobalTheory_exists_free_tensor_of_isUnit__5f2cbf569555
import Theorems.hex_64.hex_cf.Thm_P2M_GlobalTheory_exists_pow_smul_mem_range_of_surjective_baseChange__8fa7102229f8
import Theorems.hex_53.hex_30.Thm_P2M_GlobalTheory_generic_freeness__a4725f454720
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
open Classical
open ReciprocityTheory.ChartRestriction.G.Out
attribute [local instance] Over.cartesianMonoidalCategory
set_option backward.isDefEq.respectTransparency false
noncomputable section
open GlobalTheory GlobalTheory.GenSpread

theorem GlobalTheory.GenSpread.comp_linComb {S : Scheme.{0}} {A : Over S} [GrpObj A] {T T' : Over S} (t : T' ⟶ T) {n : ℕ}
    (y : Fin n → (T ⟶ A)) (c : Fin n → ℕ) : t ≫ linComb y c = linComb (fun i => t ≫ y i) c := by sorry
