-- Prove2me | Theorems.hex_b3.hex_36.Thm_GlobalTheory_LogCris_Ex_T_J_ne_bot
-- name    : GlobalTheory.LogCris.Ex.T_J_ne_bot
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T18:44:55.984367+00:00
-- url     : https://prove2.me/theorems/b336d4d5-0c43-543a-87e3-c575b12ea76a
-- title:
--   Ex: T J ne bot
-- statement:
--   The Ex construction uses the T J ne bot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/IsDPMorphismBot.lean#L447-L451
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/IsDPMorphismBot.lean#L447-L451

import Mathlib
import Definitions.hex_b3.hex_b5.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_OfNatTrans
import Definitions.hex_a2.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsDPMorphismBot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory DividedPowers
open GlobalTheory GlobalTheory.LogCris
attribute [instance] Base.ring
attribute [instance] LogFun.fin
variable {b : Base} (L : b.Fun)
attribute [instance] Thick.ring
open GlobalTheory.LogCris.Ex

theorem GlobalTheory.LogCris.Ex.T_J_ne_bot : T.J ≠ ⊥ := by sorry
