-- Prove2me | Theorems.hex_56.hex_e0.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_FactorialSumBounds_sum_Ioc_zero_eq_factorial
-- name    : Formalism.MainNotions.RamifiedCoefficientChains.S9.FactorialSumBounds.sum_Ioc_zero_eq_factorial
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T10:39:21.340975+00:00
-- url     : https://prove2.me/theorems/56e07392-761b-45d7-9ff7-18cd73fc61d3
-- title:
--   Factorial Sum Bounds: sum Ioc zero eq factorial
-- statement:
--   The Factorial Sum Bounds construction uses the sum Ioc zero eq factorial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/SumSubEqSumIocOfSub.lean#L9-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/SumSubEqSumIocOfSub.lean#L9-L16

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

theorem Formalism.MainNotions.RamifiedCoefficientChains.S9.FactorialSumBounds.sum_Ioc_zero_eq_factorial (y : ℕ) :
    ∑ m ∈ Ioc 0 y, padicValNat l m = padicValNat l y.factorial := by sorry
