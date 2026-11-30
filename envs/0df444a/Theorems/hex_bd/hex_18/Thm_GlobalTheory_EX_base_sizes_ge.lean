-- Prove2me | Theorems.hex_bd.hex_18.Thm_GlobalTheory_EX_base_sizes_ge
-- name    : GlobalTheory.EX.base_sizes_ge
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T22:56:56.397951+00:00
-- url     : https://prove2.me/theorems/bd18e41c-7c2e-54f3-8ff8-77e38527a077
-- title:
--   EX: base sizes ge
-- statement:
--   The EX construction uses the base sizes ge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/SzRowSigGaps.lean#L64-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/SzRowSigGaps.lean#L64-L94

import Mathlib
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_52.hex_12.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_PairRowIffQdRows
import Definitions.hex_6d.hex_77.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LogAddRpowMulLogPowLeRpow
import Definitions.hex_fd.hex_41.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SzRowSigGaps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.LevelStarExponents Formalism.MainNotions Formalism.MainNotions.Inhab GlobalTheory.EX NumberField
open GlobalTheory GlobalTheory.EX

theorem GlobalTheory.EX.base_sizes_ge (eps : ℝ) (he : 0 < eps) : ∃ x0 : ℝ, ∀ (s : Scale) (n : ℕ), s.eps = eps → x0 ≤ s.x →
    0 < (n : ℝ) → (n : ℝ) ≤ s.x ^ 4 → s.x ^ 430 ≤ s.b ∧ s.x ^ 430 ≤ s.b' ∧ s.x ^ 430 ≤ s.w'' n := by sorry
