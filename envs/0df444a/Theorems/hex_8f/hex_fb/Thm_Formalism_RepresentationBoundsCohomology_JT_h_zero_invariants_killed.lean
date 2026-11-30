-- Prove2me | Theorems.hex_8f.hex_fb.Thm_Formalism_RepresentationBoundsCohomology_JT_h_zero_invariants_killed
-- name    : Formalism.RepresentationBoundsCohomology.JT.h_zero_invariants_killed
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T14:44:33.471763+00:00
-- url     : https://prove2.me/theorems/8ffb2f8c-d0f0-56d6-9f19-88b9f76d6136
-- title:
--   JT: h zero invariants killed
-- statement:
--   The JT construction uses the h zero invariants killed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/CharacterSplitJumps/CharacterJumpProofs/HZeroInvariantsKilled.lean#L14-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/CharacterSplitJumps/CharacterJumpProofs/HZeroInvariantsKilled.lean#L14-L18

import Definitions.hex_59.hex_c6.Def_Formalism_WachLatticeTwists_CharacterSplitJumps_WachTwistTheoremFromTorsionBound
import Definitions.hex_16.hex_f1.Def_Formalism_WachLatticeTwists_CharacterSplitJumps_CharacterJumpProofs_InChiSplit
import Definitions.hex_62.hex_94.Def_Formalism_WachLatticeTwists_CharacterSplitJumps_CharacterJumpProofs_HZeroSplitAllPlaces
import Definitions.hex_56.hex_9a.Def_Formalism_WachLatticeTwists_CharacterSplitJumps_CharacterJumpProofs_PropLocBK
import Definitions.hex_57.hex_6c.Def_Formalism_WachLatticeTwists_CharacterSplitJumps_CharacterJumpProofs_HZeroInvariantsKilled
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
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.JT
open Formalism.NG Formalism.RepresentationBoundsCohomology.BR Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic

theorem Formalism.RepresentationBoundsCohomology.JT.h_zero_invariants_killed : HZeroInvariantsKilled := by sorry
