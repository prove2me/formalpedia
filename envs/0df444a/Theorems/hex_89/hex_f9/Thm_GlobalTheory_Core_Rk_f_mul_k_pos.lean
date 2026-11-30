-- Prove2me | Theorems.hex_89.hex_f9.Thm_GlobalTheory_Core_Rk_f_mul_k_pos
-- name    : GlobalTheory.Core.Rk.f_mul_k_pos
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T18:40:51.07964+00:00
-- url     : https://prove2.me/theorems/89f9c7c5-8fca-5fc0-8383-dfa4f11bd8e0
-- title:
--   Rk: f mul k pos
-- statement:
--   The Rk construction uses the f mul k pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/RealisedChainTorusEq.lean#L247-L251
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/RealisedChainTorusEq.lean#L247-L251

import Mathlib
import Definitions.hex_57.hex_d5.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_FiniteDimensionalMram
import Definitions.hex_4c.hex_56.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RealisedChainTorusEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Rk
open Formalism.BasicNotions

theorem GlobalTheory.Core.Rk.f_mul_k_pos (R : Ranks) : (0 : ℝ) < (R.f : ℝ) * R.k := by sorry
