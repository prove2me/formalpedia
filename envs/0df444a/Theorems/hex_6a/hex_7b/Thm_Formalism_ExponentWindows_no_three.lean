-- Prove2me | Theorems.hex_6a.hex_7b.Thm_Formalism_ExponentWindows_no_three
-- name    : Formalism.ExponentWindows.no_three
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T19:21:38.754197+00:00
-- url     : https://prove2.me/theorems/6a7ba801-b536-557e-9960-6566e15a0182
-- title:
--   Exponent Windows: no three
-- statement:
--   The Exponent Windows construction uses the no three property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/CutPlace.lean#L254-L264
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/CutPlace.lean#L254-L264

import Mathlib
import Definitions.hex_81.hex_f6.Def_Formalism_DistinguishedUnitIdeals_CoprimeProd
import Definitions.hex_8c.hex_65.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_CutPlace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.ExponentWindows
variable {n j : ℕ} [NeZero n] {thick : ZMod n → Prop}

theorem Formalism.ExponentWindows.no_three (H : ∀ a : ZMod n, thick a → ∀ k : ℕ, 1 ≤ k → k ≤ j → thick (a - k) →
      ∀ k' : ℕ, 1 ≤ k' → k' ≤ j → ¬ thick (a - k - k'))
    (c : ZMod n) (k₁ k₂ k₃ : ℕ) (h12 : k₁ < k₂) (h23 : k₂ < k₃) (h3 : k₃ ≤ j)
    (t₁ : thick (c - k₁)) (t₂ : thick (c - k₂)) (t₃ : thick (c - k₃)) : False := by sorry
