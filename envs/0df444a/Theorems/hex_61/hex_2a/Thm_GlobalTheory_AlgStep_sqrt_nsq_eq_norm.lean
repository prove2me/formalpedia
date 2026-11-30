-- Prove2me | Theorems.hex_61.hex_2a.Thm_GlobalTheory_AlgStep_sqrt_nsq_eq_norm
-- name    : GlobalTheory.AlgStep.sqrt_nsq_eq_norm
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T21:20:31.704553+00:00
-- url     : https://prove2.me/theorems/612a1b42-e0e8-4964-8c46-8f4b19408e95
-- title:
--   Alg Step: sqrt nsq eq norm
-- statement:
--   The Alg Step construction uses the sqrt nsq eq norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SqrtNsqLeOfAbsLe.lean#L14-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SqrtNsqLeOfAbsLe.lean#L14-L17

import Mathlib
import Definitions.hex_39.hex_20.Def_Formalism_RealPlaceAnalysis_StatementU
import Definitions.hex_e8.hex_00.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_SumOfSquaresIdentityHolds
import Definitions.hex_cc.hex_7a.Def_Formalism_RealPlaceAnalysis_QuotientSettingHolds
import Definitions.hex_50.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelWeilLocal_OrbitStepSpace
import Definitions.hex_41.hex_63.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RhoNNormLeAndCasimirArith
import Definitions.hex_15.hex_77.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_KtypesWithinSteps
import Definitions.hex_71.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SqrtNsqLeOfAbsLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Finset
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.AlgStep

theorem GlobalTheory.AlgStep.sqrt_nsq_eq_norm {n : ℕ} (u : Fin n → ℝ) :
    Real.sqrt (nsq u) = ‖(WithLp.toLp 2 u : EuclideanSpace ℝ (Fin n))‖ := by sorry
