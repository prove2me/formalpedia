-- Prove2me | Theorems.hex_72.hex_07.Thm_GlobalTheory_JR_MeasExist_isOpen_intMatrix
-- name    : GlobalTheory.JR.MeasExist.isOpen_intMatrix
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T13:47:39.278779+00:00
-- url     : https://prove2.me/theorems/7207569b-7ee5-53c9-8509-b84ea57a49bb
-- title:
--   Meas Exist: is Open int Matrix
-- statement:
--   The Meas Exist construction uses the is Open int Matrix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsCompactIntMatrix.lean#L10-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsCompactIntMatrix.lean#L10-L17

import Mathlib
import Definitions.hex_72.hex_38.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FourierMatch
import Definitions.hex_81.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCompactIntMatrix
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Topology
noncomputable section
open GlobalTheory GlobalTheory.JR GlobalTheory.JR.MeasExist

theorem GlobalTheory.JR.MeasExist.isOpen_intMatrix (r : ℕ) (k : Type) [NontriviallyNormedField k] [IsUltrametricDist k] :
    IsOpen {A : Matrix (Fin r) (Fin r) k | ∀ i j, ‖A i j‖ ≤ 1} := by sorry
