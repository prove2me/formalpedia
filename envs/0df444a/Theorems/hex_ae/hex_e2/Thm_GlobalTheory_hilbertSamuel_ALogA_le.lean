-- Prove2me | Theorems.hex_ae.hex_e2.Thm_GlobalTheory_hilbertSamuel_ALogA_le
-- name    : GlobalTheory.hilbertSamuel_ALogA_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T01:45:26.638402+00:00
-- url     : https://prove2.me/theorems/aee2acc6-4cad-4b28-9c72-1f362c84af4d
-- title:
--   Global Theory: hilbert Samuel ALog A le
-- statement:
--   The Global Theory construction uses the hilbert Samuel ALog A le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HilbertSamuelALogALe.lean#L5-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HilbertSamuelALogALe.lean#L5-L55

import Mathlib
import Definitions.hex_4e.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HilbertSamuelALogALe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory

theorem GlobalTheory.hilbertSamuel_ALogA_le (T D : ℕ) (PP b z : ℝ) (hD1 : 1 ≤ D) (hDT : D ≤ T) (hPP : 1 ≤ PP)
    (hb : 1 ≤ b) (hlogb : Real.log b ≤ PP) (hTP : (T : ℝ) * PP ≤ Real.sqrt b) (hz0 : 0 ≤ z)
    (hz : z ≤ 1 / 2) :
    26 * (26 * (D : ℝ) ^ 2 + 2 * z * T) * Real.log (max (26 * (26 * (D : ℝ) ^ 2 + 2 * z * T)) 1)
      ≤ 6000 * b := by sorry
