-- Prove2me | Theorems.hex_d9.hex_bb.Thm_Formalism_ExponentWindows_TwoDown_coprimeRat_pow_right
-- name    : Formalism.ExponentWindows.TwoDown.coprimeRat_pow_right
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T19:42:23.987661+00:00
-- url     : https://prove2.me/theorems/d9bb667a-9f9e-47ea-aaa5-a85bb72c5a45
-- title:
--   Two Down: coprime Rat pow right
-- statement:
--   The Two Down construction uses the coprime Rat pow right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/LevelsModConstIffOfDownDown.lean#L275-L279
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/LevelsModConstIffOfDownDown.lean#L275-L279

import Mathlib
import Definitions.hex_81.hex_f6.Def_Formalism_DistinguishedUnitIdeals_CoprimeProd
import Definitions.hex_15.hex_50.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GroundTheory
import Definitions.hex_1d.hex_37.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_LevelsModConstIffOfDownDown
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows
open Formalism.ExponentWindows.TwoDown
open PowerSeries
variable {O : Type} [CommRing O] (ϖ : O)

theorem Formalism.ExponentWindows.TwoDown.coprimeRat_pow_right {f g : PowerSeries O} (h : CoprimeRat ϖ f g) (k : ℕ) :
    CoprimeRat ϖ f (g ^ k) := by sorry
