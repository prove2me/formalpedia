-- Prove2me | Theorems.hex_87.hex_ff.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_FactorialSumBounds_sum_Ioc_padicValNat_le_div_sub_one_add_logb
-- name    : Formalism.MainNotions.RamifiedCoefficientChains.S9.FactorialSumBounds.sum_Ioc_padicValNat_le_div_sub_one_add_logb
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T10:39:27.810244+00:00
-- url     : https://prove2.me/theorems/87ffafe6-3457-4b19-a02d-f8a3c308bebd
-- title:
--   Factorial Sum Bounds: sum Ioc padic Val Nat le div sub one add logb
-- statement:
--   The Factorial Sum Bounds construction uses the sum Ioc padic Val Nat le div sub one add logb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/SumSubEqSumIocOfSub.lean#L47-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/SumSubEqSumIocOfSub.lean#L47-L65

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

theorem Formalism.MainNotions.RamifiedCoefficientChains.S9.FactorialSumBounds.sum_Ioc_padicValNat_le_div_sub_one_add_logb (k0 k1 : ℕ) (h : k0 ≤ k1) :
    ((∑ m ∈ Ioc k0 k1, padicValNat l m : ℕ) : ℝ) ≤
      ((k1 - k0 : ℕ) : ℝ) / ((l : ℝ) - 1) + Real.logb l k1 := by sorry
