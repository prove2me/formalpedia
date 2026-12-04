-- Prove2me | Theorems.hex_5e.hex_ca.Thm_GlobalTheory_PeriodSol_iterate_tm
-- name    : GlobalTheory.PeriodSol.iterate_tm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T21:15:49.725688+00:00
-- url     : https://prove2.me/theorems/5ecad781-4958-5061-9854-03ae222c9b63
-- title:
--   Period Sol: iterate tm
-- statement:
--   The Period Sol construction uses the iterate tm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsAinfFrobeniusIterateEqXiMul.lean#L26-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsAinfFrobeniusIterateEqXiMul.lean#L26-L33

import Mathlib
import Definitions.hex_4e.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsCrisP
import Definitions.hex_32.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsAlgClosedTiltFieldAndValuationRing
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_47.hex_49.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAinfFrobeniusIterateEqXiMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism
open scoped Formalism.Per
noncomputable section
open GlobalTheory GlobalTheory.PeriodSol
open Polynomial
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.PeriodSol.iterate_tm (n : ℕ) (y : Per.Fl l) :
    (⇑(Per.φA l))^[n] (Per.tm y) = Per.tm (y ^ (l ^ n)) := by sorry
