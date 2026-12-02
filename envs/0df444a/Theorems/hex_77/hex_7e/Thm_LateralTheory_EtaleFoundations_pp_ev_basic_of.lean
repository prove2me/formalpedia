-- Prove2me | Theorems.hex_77.hex_7e.Thm_LateralTheory_EtaleFoundations_pp_ev_basic_of
-- name    : LateralTheory.EtaleFoundations.pp_ev_basic_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T16:15:39.825841+00:00
-- url     : https://prove2.me/theorems/777ee52f-0819-5f38-a05f-cd7a5414d185
-- title:
--   Etale Foundations: pp ev basic of
-- statement:
--   The Etale Foundations construction uses the pp ev basic of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/PpEvBasicPf.lean#L50-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/PpEvBasicPf.lean#L50-L55

import Definitions.hex_84.hex_95.Def_Development_EtaleCohomology_TateTwists_EtaleSemilinearCohomologyOperationExistsOfEvalua
import Definitions.hex_26.hex_9f.Def_Development_EtaleCohomology_KummerTheory_CupAWCutEv
import Definitions.hex_ba.hex_51.Def_Development_EtaleCohomology_TateTwists_PpEvBasicPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory.EtaleFoundations.EvBasicPf LateralTheory.KummerTheory.AW

theorem LateralTheory.EtaleFoundations.pp_ev_basic_of : LateralTheory.EtaleFoundations.pp_ev_basic := by sorry
