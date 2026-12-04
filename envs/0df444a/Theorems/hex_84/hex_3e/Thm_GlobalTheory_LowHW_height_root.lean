-- Prove2me | Theorems.hex_84.hex_3e.Thm_GlobalTheory_LowHW_height_root
-- name    : GlobalTheory.LowHW.height_root
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T20:24:42.562833+00:00
-- url     : https://prove2.me/theorems/843ed344-8407-57e3-8094-bf05c18e8da4
-- title:
--   Low HW: height root
-- statement:
--   The Low HW construction uses the height root property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqLowKOfLeLowKSub.lean#L10-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqLowKOfLeLowKSub.lean#L10-L12

import Mathlib
import Definitions.hex_36.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothReal
import Definitions.hex_51.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemUJsetOfKset
import Definitions.hex_d9.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqLowKOfLeLowKSub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset Formalism.MainNotions.S
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.LowHW

theorem GlobalTheory.LowHW.height_root {n : ℕ} (a b : Fin n) :
    ∑ i : Fin n, ((i : ℕ) : ℝ) * Formalism.REAL.root a b i = ((a : ℕ) : ℝ) - ((b : ℕ) : ℝ) := by sorry
