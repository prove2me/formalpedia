-- Prove2me | Theorems.hex_70.hex_ac.Thm_GlobalTheory_AdelicSchur_mixed_eq_zero
-- name    : GlobalTheory.AdelicSchur.mixed_eq_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T03:31:04.842584+00:00
-- url     : https://prove2.me/theorems/70ac761d-62d7-589f-95bd-3269b113701b
-- title:
--   Adelic Schur: mixed eq zero
-- statement:
--   The Adelic Schur construction uses the mixed eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryOperatorCommutesSchrodinger.lean#L22-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryOperatorCommutesSchrodinger.lean#L22-L41

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_ec.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasurableThetaSumOfSchrodinger
import Definitions.hex_ef.hex_47.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EqZeroOfFourierEqZero
import Definitions.hex_72.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardAdelicAddCharNontrivialFinitePlace
import Definitions.hex_33.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSchwartzMemL2
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_1a.hex_81.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasDerivAtThetaSumHeisenbergLine
import Definitions.hex_0f.hex_09.Def_GroundTheory_GlobalFields_SemilocalAlgebras_NormTrace
import Definitions.hex_55.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryOperatorCommutesSchrodinger
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open NumberField MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions.TH GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.FockAlg GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RealLift
noncomputable section
open GlobalTheory GlobalTheory.AdelicSchur
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.AdelicSchur.mixed_eq_zero (u : mixedEmbedding.mixedSpace F)
    (h : ∀ s, Algebra.trace ℝ (mixedEmbedding.mixedSpace F) (u * s) = 0) : u = 0 := by sorry
