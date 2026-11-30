-- Prove2me | Theorems.hex_af.hex_7b.Thm_LateralTheory_EtaleFoundations_MuListPf_ulift_natCast
-- name    : LateralTheory.EtaleFoundations.MuListPf.ulift_natCast
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T20:51:03.418677+00:00
-- url     : https://prove2.me/theorems/af7b08fb-8960-5fac-916e-ff8440d61bb2
-- title:
--   Mu List Pf: ulift nat Cast
-- statement:
--   The Mu List Pf construction uses the ulift nat Cast property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/MuRootListProductOneSumEtaleLocallyZero.lean#L10-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/MuRootListProductOneSumEtaleLocallyZero.lean#L10-L15

import Definitions.hex_f9.hex_f6.Def_Development_EtaleCohomology_TateTwists_ExistsEtaleMonoMuTwistQuotientOfRootListsLocally
import Definitions.hex_c4.hex_32.Def_Development_EtaleCohomology_TateTwists_EtaleTorsionCohomologyPrimaryLocalization
import Definitions.hex_81.hex_88.Def_Development_EtaleCohomology_TateTwists_EtaleTorsionCohomologyPrimaryPartBasic
import Definitions.hex_f3.hex_30.Def_Development_EtaleCohomology_TateTwists_EtaleTorsionCohomologyLocalizationBasic
import Definitions.hex_9b.hex_52.Def_Development_EtaleCohomology_TateTwists_MuRootListProductOneSumEtaleLocallyZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.MuListPf

theorem LateralTheory.EtaleFoundations.MuListPf.ulift_natCast (q : ℕ) [NeZero q] (a : ZMod q) :
    ((a.val : ℕ) : ULift.{1} (ZMod q)) = ULift.up a := by sorry
