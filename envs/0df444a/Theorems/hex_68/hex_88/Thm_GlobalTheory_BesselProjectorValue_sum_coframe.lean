-- Prove2me | Theorems.hex_68.hex_88.Thm_GlobalTheory_BesselProjectorValue_sum_coframe
-- name    : GlobalTheory.BesselProjectorValue.sum_coframe
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T21:30:01.938847+00:00
-- url     : https://prove2.me/theorems/6888fe74-8339-5a08-bfc9-273e216005aa
-- title:
--   Bessel Projector Value: sum coframe
-- statement:
--   The Bessel Projector Value construction uses the sum coframe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/DualTensorBesselMoment.lean#L63-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/DualTensorBesselMoment.lean#L63-L74

import Mathlib
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_1a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementE
import Definitions.hex_15.hex_b7.Def_Formalism_RealPlaceAnalysis_StatementKT
import Definitions.hex_db.hex_db.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_GBasic
import Definitions.hex_25.hex_09.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContinuousMulMt
import Definitions.hex_42.hex_be.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CasimirScalarOfCapelliDeterminantEigenvalueStatement
import Definitions.hex_1a.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FrameWConjMatrixUnitsStatement
import Definitions.hex_08.hex_92.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ProjectorEntryValueUnderLinearFunctionalStatement
import Definitions.hex_ed.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BesselLieTriangularVanishingStatement
import Definitions.hex_ce.hex_df.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BesselFrameEntryRelationStatement
import Definitions.hex_e4.hex_93.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_QuantumDeterminantEigenvalueStatement
import Definitions.hex_7a.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DualTensorCayleyCompatibleStatement
import Definitions.hex_bd.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SmoothVectorsDiscreteSeriesGlModuleStatement
import Definitions.hex_a1.hex_27.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SplitCasimirEigenvalueOnDualTensorSummandStatement
import Definitions.hex_93.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DualTensorBesselMoment
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
open GlobalTheory
open GlobalTheory.BesselProjectorValue

theorem GlobalTheory.BesselProjectorValue.sum_coframe {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] (g : Matrix (Fin n) (Fin n) ℂ) (hg : IsUnit g)
    (ω : Fin n → ℂ) (v : V) (c : Fin n) :
    ∑ d, g⁻¹ d c • ((gᵀ *ᵥ ω) d • v) = ω c • v := by sorry
