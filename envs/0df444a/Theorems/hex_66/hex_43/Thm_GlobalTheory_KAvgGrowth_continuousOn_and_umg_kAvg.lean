-- Prove2me | Theorems.hex_66.hex_43.Thm_GlobalTheory_KAvgGrowth_continuousOn_and_umg_kAvg
-- name    : GlobalTheory.KAvgGrowth.continuousOn_and_umg_kAvg
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T14:45:58.675008+00:00
-- url     : https://prove2.me/theorems/66439d13-be9e-5cbb-ac3f-2ee78332a863
-- title:
--   KAvg Growth: continuous On and umg k Avg
-- statement:
--   The KAvg Growth construction uses the continuous On and umg k Avg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/CompactAverageContinuousOnUniformModerateGrowth.lean#L29-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/CompactAverageContinuousOnUniformModerateGrowth.lean#L29-L147

import Mathlib
import Definitions.hex_38.hex_1d.Def_Formalism_LocalToGlobal_BesselHermitianTheta_AllTied
import Definitions.hex_1e.hex_b7.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_FinitePartTypes
import Definitions.hex_9d.hex_eb.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DiscreteSeriesUpqExistsIffDsExists_9f0bd1a8d54ec461
import Definitions.hex_40.hex_b9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DiscreteSeriesUpqUniqueOfClassification_2cc76c1c64bb9e36
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_b0.hex_44.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasDRepIffHasDerivAt_dc9ea9b8b1bb4d2b
import Definitions.hex_8d.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasTypeAllAddOfEquiv
import Definitions.hex_c0.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OneAddHsConjLe
import Definitions.hex_ee.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOnAtTau
import Definitions.hex_6f.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CoefBoundOfCasselmanWallach
import Definitions.hex_7f.hex_42.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormSubLeOfDerivIcc
import Definitions.hex_a7.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExpSecondKindCoordinatesStatement
import Definitions.hex_66.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HasFDerivAtDerFamProdExpStatement
import Definitions.hex_67.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_DerFamExpandWordsStatement
import Definitions.hex_05.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_MeasurableDerFamCompStatement
import Definitions.hex_df.hex_78.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AvgDerFamGrowthStatement
import Definitions.hex_1f.hex_84.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ContinuousOnAvgRightTranslatesStatement
import Definitions.hex_5f.hex_17.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CompactAverageContinuousOnUniformModerateGrowth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Matrix
open Formalism.REAL GlobalTheory.SmoothGlob GlobalTheory.TypeSum
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open MeasureTheory Filter Topology
open GlobalTheory GlobalTheory.KAvgGrowth

theorem GlobalTheory.KAvgGrowth.continuousOn_and_umg_kAvg : ∀ (n : ℕ) (ε : Fin n → Bool) (f : GlobalTheory.TypeSum.Mx n → ℂ), ContinuousOn f (UJset ε) → GlobalTheory.TypeSum.UMG ε f →
    ∀ e : ↥(Formalism.REAL.KG ε) → ℂ, Continuous e →
    ContinuousOn (fun y => ∫ k, e k * f (y * Formalism.REAL.toMK k) ∂(Formalism.REAL.muK ε)) (UJset ε) ∧
    GlobalTheory.TypeSum.UMG ε (fun y => ∫ k, e k * f (y * Formalism.REAL.toMK k) ∂(Formalism.REAL.muK ε)) := by sorry
