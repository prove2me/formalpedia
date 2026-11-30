-- Prove2me | Theorems.hex_ba.hex_5c.Thm_Formalism_IndefR_Mult_goodPar_of_enum
-- name    : Formalism.IndefR.Mult.goodPar_of_enum
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T15:57:41.468417+00:00
-- url     : https://prove2.me/theorems/ba5c01b9-660a-50d2-b067-a3572de9779a
-- title:
--   Mult: good Par of enum
-- statement:
--   The Mult construction uses the good Par of enum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/MultGood.lean#L12-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/MultGood.lean#L12-L18

import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_62.hex_87.Def_Formalism_LocalToGlobal_HeckeThetaElements_DefsWt
import Definitions.hex_12.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_MultGood
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.NTheta
open Formalism Formalism.IndefR Formalism.IndefR.Mult
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.IndefR.Mult.goodPar_of_enum {n p q : ℕ} (L : Fin n → ℚ) (s : Fin n → Bool) (hL : StrictAnti L)
    (hi : ∀ a, ∃ z : ℤ, (L a : ℝ) - ((n : ℝ) - 1) / 2 = z)
    (hp : (Finset.univ.filter fun a => s a = true).card = p)
    (hq : (Finset.univ.filter fun a => s a = false).card = q) :
    GoodPar n p q (Finset.univ.image fun a => (L a, s a)) := by sorry
