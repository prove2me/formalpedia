-- Prove2me | Theorems.hex_78.hex_a5.Thm_LateralTheory_E_StandardPushout_isPullback_sp
-- name    : LateralTheory.E.StandardPushout.isPullback_sp
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:57:21.302983+00:00
-- url     : https://prove2.me/theorems/78a50ba4-af47-56f4-b6fd-f17ef5bad29b
-- title:
--   Standard Pushout: is Pullback sp
-- statement:
--   The Standard Pushout construction uses the is Pullback sp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/StdPBPf.lean#L77-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/StdPBPf.lean#L77-L80

import Definitions.hex_08.hex_1b.Def_Development_EtaleCohomology_EtaleSheaves_PullInjOfIso
import Definitions.hex_c4.hex_82.Def_Development_EtaleCohomology_EtaleSheaves_StdPBPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.StandardPushout
variable {S : Type} [CommRing S] (f g : S)

theorem LateralTheory.E.StandardPushout.isPullback_sp :
    IsPullback (spMap (LateralTheory.E.t_E1Cut.rL f g)) (spMap (LateralTheory.E.t_E1Cut.rR f g))
      (spMap (algebraMap S (Localization.Away f))) (spMap (algebraMap S (Localization.Away g))) := by sorry
