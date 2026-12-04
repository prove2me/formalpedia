-- Prove2me | Theorems.hex_b2.hex_83.Thm_Formalism_RepresentationBoundsCohomology_SF_split_all_second_form
-- name    : Formalism.RepresentationBoundsCohomology.SF.split_all_second_form
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T20:53:00.423154+00:00
-- url     : https://prove2.me/theorems/b2830d3e-60e3-589d-83d4-6ec782d735ec
-- title:
--   SF: split all second form
-- statement:
--   The SF construction uses the split all second form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/RealDisplaySplitting/RealDisplayProofs/SplitF.lean#L13-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/RealDisplaySplitting/RealDisplayProofs/SplitF.lean#L13-L117

import Definitions.hex_3b.hex_60.Def_Formalism_WachLatticeTwists_RealDisplaySplitting_RealDisplayProofs_RealizationAllFormsHolds
import Definitions.hex_1d.hex_48.Def_Formalism_WachLatticeTwists_SplitClassesAll_SplitClassesProofs_TheoremNFiveSplitRankForm
import Definitions.hex_42.hex_97.Def_Formalism_WachLatticeTwists_RealDisplaySplitting_RealDisplayProofs_SplitF
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Classical
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.SF
open Formalism.NG Formalism.RepresentationBoundsCohomology.BR Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic Formalism.RepresentationBoundsCohomology.JL Formalism.RepresentationBoundsCohomology.JT Formalism.RepresentationBoundsCohomology.JS Formalism.RepresentationBoundsCohomology.SplitClassesAll
set_option maxHeartbeats 4000000

theorem Formalism.RepresentationBoundsCohomology.SF.split_all_second_form : SplitAllF := by sorry
