-- Prove2me | Theorems.hex_9e.hex_7a.Thm_LateralTheory_E_TorEtPf_awayMap_eq
-- name    : LateralTheory.E.TorEtPf.awayMap_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:58:19.786387+00:00
-- url     : https://prove2.me/theorems/9e7aaa6f-e554-5c50-b90e-271a08c687fc
-- title:
--   Tor Et Pf: away Map eq
-- statement:
--   The Tor Et Pf construction uses the away Map eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/TorEtPf.lean#L73-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/TorEtPf.lean#L73-L85

import Definitions.hex_f1.hex_a1.Def_Development_EtaleCohomology_EtaleSheaves_LCSplitPf
import Definitions.hex_ba.hex_34.Def_Development_EtaleCohomology_EtaleSheaves_TorEtPf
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
open LateralTheory LateralTheory.E LateralTheory.E.TorEtPf

theorem LateralTheory.E.TorEtPf.awayMap_eq (S C ι : Type) [CommRing S] [CommRing C] [Algebra S C] (f : S)
    (e : Localization.Away (algebraMap S C f) ≃ₐ[S] (ι → Localization.Away f)) :
    Localization.awayMap (algebraMap S C) f =
      (e.symm : (ι → Localization.Away f) →+* Localization.Away (algebraMap S C f)).comp
        (algebraMap (Localization.Away f) (ι → Localization.Away f)) := by sorry
