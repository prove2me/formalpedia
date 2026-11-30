-- Prove2me | Theorems.hex_58.hex_cb.Thm_LateralTheory_E_TorSecPf_rR_alg
-- name    : LateralTheory.E.TorSecPf.rR_alg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:57:28.450042+00:00
-- url     : https://prove2.me/theorems/58cbce27-8302-541a-9c78-611dae524cd3
-- title:
--   Tor Sec Pf: r R alg
-- statement:
--   The Tor Sec Pf construction uses the r R alg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/TorSecPf.lean#L53-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/TorSecPf.lean#L53-L54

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

theorem LateralTheory.E.TorSecPf.rR_alg (a : S) : rR f g (algebraMap S _ a) = algebraMap S _ a := by sorry
