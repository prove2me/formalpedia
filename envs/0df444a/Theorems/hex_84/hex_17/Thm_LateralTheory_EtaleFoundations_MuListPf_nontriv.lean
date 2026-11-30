-- Prove2me | Theorems.hex_84.hex_17.Thm_LateralTheory_EtaleFoundations_MuListPf_nontriv
-- name    : LateralTheory.EtaleFoundations.MuListPf.nontriv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T20:51:13.859709+00:00
-- url     : https://prove2.me/theorems/84174267-a64b-53b7-9522-bebb9f173514
-- title:
--   Mu List Pf: nontriv
-- statement:
--   The Mu List Pf construction uses the nontriv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/MuRootListProductOneSumEtaleLocallyZero.lean#L53-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/MuRootListProductOneSumEtaleLocallyZero.lean#L53-L54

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

theorem LateralTheory.EtaleFoundations.MuListPf.nontriv (V : Scheme.{0}) (x : V) : Nontrivial Γ(V, ⊤) := by sorry
