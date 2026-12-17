-- Prove2me | Theorems.hex_6d.hex_f9.Thm_GlobalTheory_T_jacquetRallisUnitMatch_step_of_one_le_norm
-- name    : GlobalTheory.T.jacquetRallisUnitMatch_step_of_one_le_norm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T14:23:57.638497+00:00
-- url     : https://prove2.me/theorems/6df9800b-ab77-5f08-8cc7-a458ce34fe4f
-- title:
--   T: jacquet Rallis Unit Match step of one le norm
-- statement:
--   The T construction uses the jacquet Rallis Unit Match step of one le norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/JacquetRallisUnitMatchStepOfOneLeNormStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/JacquetRallisUnitMatchStepOfOneLeNormStatement.lean#L6-L7

import Mathlib
import Definitions.hex_30.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_JacquetRallisUnitMatchStepOfOneLeNorm
import Definitions.hex_5f.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsTestRep
import Definitions.hex_a2.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_JacquetRallisUnitMatchStepOfOneLeNormStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.JR Matrix MeasureTheory Filter Topology
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.jacquetRallisUnitMatch_step_of_one_le_norm : ∀ r : ℕ, UnitMatch r → ∀ (F E : Type) [NontriviallyNormedField F] [NontriviallyNormedField E] [NormedAlgebra F E] [StarRing E] [Unram F E] (M : Meas (r + 1) F E) (a : Inv (r + 1) F), Delta a ≠ 0 → 1 ≤ ‖mom (sec a) 0‖ → MatchAt M (unitG (r + 1) F) (unitU (r + 1) F E) a := by sorry
