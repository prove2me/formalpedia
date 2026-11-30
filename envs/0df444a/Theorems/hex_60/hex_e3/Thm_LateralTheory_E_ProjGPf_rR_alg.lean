-- Prove2me | Theorems.hex_60.hex_e3.Thm_LateralTheory_E_ProjGPf_rR_alg
-- name    : LateralTheory.E.ProjGPf.rR_alg
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T20:29:35.111255+00:00
-- url     : https://prove2.me/theorems/60e3672f-b6f2-51ea-babe-9dfdbecf38a3
-- title:
--   Proj GPf: r R alg
-- statement:
--   The Proj GPf construction uses the r R alg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ProjGPf.lean#L17-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ProjGPf.lean#L17-L19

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

theorem LateralTheory.E.ProjGPf.rR_alg (f g : S) (a : S) :
    rR f g (algebraMap S _ a) = algebraMap S (Localization.Away (f * g)) a := by sorry
