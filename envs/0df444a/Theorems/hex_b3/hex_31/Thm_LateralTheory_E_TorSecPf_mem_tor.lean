-- Prove2me | Theorems.hex_b3.hex_31.Thm_LateralTheory_E_TorSecPf_mem_tor
-- name    : LateralTheory.E.TorSecPf.mem_tor
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:57:28.062507+00:00
-- url     : https://prove2.me/theorems/b331d5fc-5088-5bba-bc7d-d1c95820b3e6
-- title:
--   Tor Sec Pf: mem tor
-- statement:
--   The Tor Sec Pf construction uses the mem tor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/TorSecPf.lean#L46-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/TorSecPf.lean#L46-L49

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

theorem LateralTheory.E.TorSecPf.mem_tor (hε : CompleteOrthogonalIdempotents ε) (x : Amb f g q) :
    x ∈ Tor f g hε ↔ ∀ k, rL f g (x.1 k) = ∑ c, ε c * rR f g (x.2 (k + c)) := by sorry
