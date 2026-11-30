-- Prove2me | Theorems.hex_b8.hex_73.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_FactorialSumBounds_padicValNat_factorial_le_div_sub_one
-- name    : Formalism.MainNotions.RamifiedCoefficientChains.S9.FactorialSumBounds.padicValNat_factorial_le_div_sub_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T10:39:18.527813+00:00
-- url     : https://prove2.me/theorems/b873a86c-45a5-57df-a844-c96eadebc03f
-- title:
--   Factorial Sum Bounds: padic Val Nat factorial le div sub one
-- statement:
--   The Factorial Sum Bounds construction uses the padic Val Nat factorial le div sub one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/SumSubEqSumIocOfSub.lean#L18-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/SumSubEqSumIocOfSub.lean#L18-L29

import Mathlib
import Definitions.hex_88.hex_70.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumSubEqSumIocOfSub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.RamifiedCoefficientChains Formalism.MainNotions.RamifiedCoefficientChains.S9 Formalism.MainNotions.RamifiedCoefficientChains.S9.FactorialSumBounds
open Finset
variable (l : ℕ) [hl : Fact l.Prime]

theorem Formalism.MainNotions.RamifiedCoefficientChains.S9.FactorialSumBounds.padicValNat_factorial_le_div_sub_one (y : ℕ) :
    ((padicValNat l y.factorial : ℕ) : ℝ) ≤ (y : ℝ) / ((l : ℝ) - 1) := by sorry
