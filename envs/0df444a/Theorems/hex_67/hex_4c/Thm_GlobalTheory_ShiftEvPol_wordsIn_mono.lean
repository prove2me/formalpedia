-- Prove2me | Theorems.hex_67.hex_4c.Thm_GlobalTheory_ShiftEvPol_wordsIn_mono
-- name    : GlobalTheory.ShiftEvPol.wordsIn_mono
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T11:42:14.183488+00:00
-- url     : https://prove2.me/theorems/674ccd73-1edb-585d-86c6-4b80acf65954
-- title:
--   Shift Ev Pol: words In mono
-- statement:
--   The Shift Ev Pol construction uses the words In mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigAGoodModelEvaluationThird.lean#L47-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigAGoodModelEvaluationThird.lean#L47-L48

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_a2.hex_b6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsFinsetOfEventually
import Definitions.hex_95.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LintegralFintypeProdEqProd
import Definitions.hex_ec.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdemSmulUnitary
import Definitions.hex_69.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DOpMemDStep
import Definitions.hex_4d.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulRealAdEqZero
import Definitions.hex_59.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ActsDIffDOp
import Definitions.hex_cb.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockVacuaSpanFiniteDimensionalDualPairStatement
import Definitions.hex_e6.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimensionalArchimedeanSchwartzFockOperatorStatement
import Definitions.hex_c3.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchrodingerOperatorsCommutatorScalarStatement
import Definitions.hex_82.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchrodingerTranslationOperatorShiftStatement
import Definitions.hex_80.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeisenbergEquivariantIsometry
import Definitions.hex_11.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardEvaluationGoodModelStatement
import Definitions.hex_20.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardEvaluationModelIntegral
import Definitions.hex_7a.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianSkewAdaptedDecompositionStatement
import Definitions.hex_8f.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigurationAGaussianIntegralStatement
import Definitions.hex_4e.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigurationALocalEvaluation
import Definitions.hex_7a.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigurationALocalIntegralStatement
import Definitions.hex_ad.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAGoodModelEvaluationThird
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix ENNReal
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.ConeEuler
open GlobalTheory.ThK.EvAt0.PolD GlobalTheory.ArchUniq GlobalTheory.ArchUniq.Coord
open GlobalTheory.Doubling (absE absEv unitFin ideleAt)
open Classical
noncomputable section
open GlobalTheory GlobalTheory.ShiftEvPol
variable {M₀ M₁ ι ι₁ : Type} [AddCommGroup M₀] [Module ℂ M₀] [AddCommGroup M₁] [Module ℂ M₁]

theorem GlobalTheory.ShiftEvPol.wordsIn_mono (D : ι → M₀ →ₗ[ℂ] M₀) (S : Set ι) (P : Submodule ℂ M₀) : Monotone (wordsIn D S P) := by sorry
