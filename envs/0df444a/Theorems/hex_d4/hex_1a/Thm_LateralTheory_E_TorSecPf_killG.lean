-- Prove2me | Theorems.hex_d4.hex_1a.Thm_LateralTheory_E_TorSecPf_killG
-- name    : LateralTheory.E.TorSecPf.killG
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:58:47.194134+00:00
-- url     : https://prove2.me/theorems/d41a9d37-ed7b-4568-9a07-1ca041f53ce0
-- title:
--   Tor Sec Pf: kill G
-- statement:
--   The Tor Sec Pf construction uses the kill G property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/TorSecPf.lean#L157-L165
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/TorSecPf.lean#L157-L165

import Definitions.hex_f1.hex_a1.Def_Development_EtaleCohomology_EtaleSheaves_LCSplitPf
import Definitions.hex_14.hex_9b.Def_Development_EtaleCohomology_EtaleSheaves_TorSecPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LateralTheory.E.t_E1Cut LateralTheory.E.LCSplitPf
open LateralTheory LateralTheory.E LateralTheory.E.TorSecPf
variable {q : ℕ} [NeZero q] {S : Type} [CommRing S] {f g : S} {ε : ZMod q → Localization.Away (f * g)}
  (hε : CompleteOrthogonalIdempotents ε)
include hε

theorem LateralTheory.E.TorSecPf.killG (s : Tor f g hε →+* S) (hs : ∀ a, s (torMap f g hε a) = a) (t : Tor f g hε)
    (h0 : (t : Amb f g q).2 = 0) : algebraMap S (Localization.Away g) (s t) = 0 := by sorry
