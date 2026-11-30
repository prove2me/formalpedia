-- Prove2me | Theorems.hex_d8.hex_c6.Thm_UpperTheory_V_PropA_growth
-- name    : UpperTheory.V.PropA.growth
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T02:30:07.373273+00:00
-- url     : https://prove2.me/theorems/d8c65845-7798-4ae4-a6e1-1ed3c22fc225
-- title:
--   Prop A: growth
-- statement:
--   The Prop A construction uses the growth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AdditiveValuationNorms/Growth.lean#L11-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AdditiveValuationNorms/Growth.lean#L11-L56

import Mathlib
import Definitions.hex_03.hex_d2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AdditiveValuationNorms_CokLenLeOfRangeLe
import Definitions.hex_f3.hex_f5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AdditiveValuationNorms_UnipPow
import Definitions.hex_aa.hex_e5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AdditiveValuationNorms_Imports
import Definitions.hex_86.hex_12.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AdditiveValuationNorms_PowIn
import Definitions.hex_a5.hex_c2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AdditiveValuationNorms_ImportsMore
import Definitions.hex_01.hex_82.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AdditiveValuationNorms_ImportsBis
import Definitions.hex_49.hex_34.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AdditiveValuationNorms_Growth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory.V UpperTheory.V.PropA

theorem UpperTheory.V.PropA.growth :
    ∀ (l : ℕ) [Fact l.Prime] (X : Type) [AddCommGroup X] [Module ℤ_[l] X] (R : ℕ) (g : Module.End ℤ_[l] X), GenBy l R X → Unip g → ∀ m : ℕ,
      cokLen (g ^ l ^ m - 1) ≤ cokLen (g ^ l ^ jZero l R - 1) + ((R * (m - jZero l R) : ℕ) : ℕ∞) := by sorry
