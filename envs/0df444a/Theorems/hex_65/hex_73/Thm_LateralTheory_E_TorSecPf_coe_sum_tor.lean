-- Prove2me | Theorems.hex_65.hex_73.Thm_LateralTheory_E_TorSecPf_coe_sum_tor
-- name    : LateralTheory.E.TorSecPf.coe_sum_tor
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:58:30.713299+00:00
-- url     : https://prove2.me/theorems/65738190-b9a7-4bd0-b0c7-dd6fd9e613bc
-- title:
--   Tor Sec Pf: coe sum tor
-- statement:
--   The Tor Sec Pf construction uses the coe sum tor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/TorSecPf.lean#L271-L272
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/TorSecPf.lean#L271-L272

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

theorem LateralTheory.E.TorSecPf.coe_sum_tor (t : ZMod q → Tor f g hε) : ((∑ k, t k : Tor f g hε) : Amb f g q) = ∑ k, (t k : Amb f g q) := by sorry
