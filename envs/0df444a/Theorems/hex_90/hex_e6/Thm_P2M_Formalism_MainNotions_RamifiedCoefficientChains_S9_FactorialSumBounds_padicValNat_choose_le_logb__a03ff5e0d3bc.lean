-- Prove2me | Theorems.hex_90.hex_e6.Thm_P2M_Formalism_MainNotions_RamifiedCoefficientChains_S9_FactorialSumBounds_padicValNat_choose_le_logb__a03ff5e0d3bc
-- name    : P2M_Formalism_MainNotions_RamifiedCoefficientChains_S9_FactorialSumBounds_padicValNat_choose_le_logb__a03ff5e0d3bc
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T13:23:51.671314+00:00
-- url     : https://prove2.me/theorems/90e632e6-79b2-45ed-8184-9cbf6f3758ca
-- title:
--   P2 M Formalism Main Notions Ramified Coefficient Chains S9 Factorial Sum Bounds padic Val Nat choose le logb  a03ff5e0d3bc: P2 M Formalism Main Notions Ramified Coefficient Chains S9 Factorial Sum Bou
-- statement:
--   The P2 M Formalism Main Notions Ramified Coefficient Chains S9 Factorial Sum Bounds padic Val Nat choose le logb  a03ff5e0d3bc construction uses the P2 M Formalism Main Notions Ramified Coefficient Chains S9 Factorial Sum Bounds padic Val Nat choose le logb  a03ff5e0d3bc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/SumSubEqSumIocOfSub.lean#L31-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/SumSubEqSumIocOfSub.lean#L31-L45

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

theorem P2M_Formalism_MainNotions_RamifiedCoefficientChains_S9_FactorialSumBounds_padicValNat_choose_le_logb__a03ff5e0d3bc (k n : ℕ) :
    ((padicValNat l (k.choose n) : ℕ) : ℝ) ≤ Real.logb l k := by sorry

alias «Formalism».«MainNotions».«RamifiedCoefficientChains».«S9».«FactorialSumBounds».«padicValNat_choose_le_logb'» := P2M_Formalism_MainNotions_RamifiedCoefficientChains_S9_FactorialSumBounds_padicValNat_choose_le_logb__a03ff5e0d3bc
