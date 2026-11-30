-- Prove2me | Theorems.hex_bf.hex_80.Thm_UpperTheory_V_PropA_unipPow
-- name    : UpperTheory.V.PropA.unipPow
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T00:22:02.721439+00:00
-- url     : https://prove2.me/theorems/bf80b8f8-f508-4861-aa9a-02d6d48a7407
-- title:
--   Prop A: unip Pow
-- statement:
--   The Prop A construction uses the unip Pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AdditiveValuationNorms/UnipPow.lean#L8-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AdditiveValuationNorms/UnipPow.lean#L8-L46

import Mathlib
import Definitions.hex_03.hex_d2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AdditiveValuationNorms_CokLenLeOfRangeLe
import Definitions.hex_6d.hex_c8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AdditiveValuationNorms_NilLen
import Definitions.hex_e0.hex_87.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AdditiveValuationNorms_CokLen
import Definitions.hex_f3.hex_f5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AdditiveValuationNorms_UnipPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory.V UpperTheory.V.PropA

theorem UpperTheory.V.PropA.unipPow :
    ∀ (l : ℕ) [Fact l.Prime] (X : Type) [AddCommGroup X] [Module ℤ_[l] X] (R : ℕ) (g : Module.End ℤ_[l] X), GenBy l R X → Unip g → InPow 1 ((g - 1) ^ R) := by sorry
