-- Prove2me | Theorems.hex_9a.hex_0b.Thm_LateralTheory_E_ProjGPf_rL_alg
-- name    : LateralTheory.E.ProjGPf.rL_alg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T20:27:55.608337+00:00
-- url     : https://prove2.me/theorems/9a0b5b6d-434d-470e-bf2a-e65476771084
-- title:
--   Proj GPf: r L alg
-- statement:
--   The Proj GPf construction uses the r L alg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ProjGPf.lean#L13-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ProjGPf.lean#L13-L15

import Definitions.hex_ba.hex_34.Def_Development_EtaleCohomology_EtaleSheaves_TorEtPf
import Definitions.hex_d2.hex_3a.Def_Development_EtaleCohomology_EtaleSheaves_ProjGPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LateralTheory.E.t_E1Cut LateralTheory.E.LCSplitPf LateralTheory.E.TorEtPf
open LateralTheory LateralTheory.E LateralTheory.E.ProjGPf
variable {S : Type} [CommRing S]

theorem LateralTheory.E.ProjGPf.rL_alg (f g : S) (a : S) :
    rL f g (algebraMap S _ a) = algebraMap S (Localization.Away (f * g)) a := by sorry
