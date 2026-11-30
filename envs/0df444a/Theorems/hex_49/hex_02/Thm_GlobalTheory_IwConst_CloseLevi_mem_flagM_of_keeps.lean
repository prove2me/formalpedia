-- Prove2me | Theorems.hex_49.hex_02.Thm_GlobalTheory_IwConst_CloseLevi_mem_flagM_of_keeps
-- name    : GlobalTheory.IwConst.CloseLevi.mem_flagM_of_keeps
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T02:04:02.23805+00:00
-- url     : https://prove2.me/theorems/49024ef9-3f77-532c-b4f7-cb56fbda144d
-- title:
--   Close Levi: mem flag M of keeps
-- statement:
--   The Close Levi construction uses the mem flag M of keeps property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IwasawaNearOneCompactNearLeviIntersection.lean#L24-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IwasawaNearOneCompactNearLeviIntersection.lean#L24-L29

import Mathlib
import Definitions.hex_f5.hex_46.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableSetHsBall
import Definitions.hex_e5.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicFlagUnipotentRadicalClosedSubgroupKeeps
import Definitions.hex_73.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicFlagLeviMaxCompactClosedSubgroups
import Definitions.hex_e9.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IwasawaNearOneCompactNearLeviIntersection
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.IwConst
open GlobalTheory GlobalTheory.IwConst GlobalTheory.IwConst.CloseLevi
variable {n : ℕ} {ε : Fin n → Bool}

theorem GlobalTheory.IwConst.CloseLevi.mem_flagM_of_keeps {a : ℕ} (W : Fin (a + 1) → Submodule ℂ (Fin n → ℂ)) {l : Formalism.REAL.UJ ε}
    (hl : l ∈ maxK ε) (h : ∀ i, ∀ y ∈ W i, uMat l *ᵥ y ∈ W i) : l ∈ flagM ε W := by sorry
