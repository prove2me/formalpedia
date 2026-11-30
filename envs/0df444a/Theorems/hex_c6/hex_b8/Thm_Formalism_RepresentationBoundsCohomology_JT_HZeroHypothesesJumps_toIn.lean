-- Prove2me | Theorems.hex_c6.hex_b8.Thm_Formalism_RepresentationBoundsCohomology_JT_HZeroHypothesesJumps_toIn
-- name    : Formalism.RepresentationBoundsCohomology.JT.HZeroHypothesesJumps.toIn
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T14:46:09.709045+00:00
-- url     : https://prove2.me/theorems/c6b88718-625b-52d3-a3e0-277820b52a85
-- title:
--   HZero Hypotheses Jumps: to In
-- statement:
--   The HZero Hypotheses Jumps construction uses the to In property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/CharacterSplitJumps/CharacterJumpProofs/TheoremNFiveTopSplitTb.lean#L15-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/CharacterSplitJumps/CharacterJumpProofs/TheoremNFiveTopSplitTb.lean#L15-L18

import Definitions.hex_16.hex_4e.Def_Formalism_WachLatticeTwists_CharacterSplitJumps_WachTwistSplitTheoremFromTorsionBound
import Definitions.hex_57.hex_6c.Def_Formalism_WachLatticeTwists_CharacterSplitJumps_CharacterJumpProofs_HZeroInvariantsKilled
import Definitions.hex_12.hex_fe.Def_Formalism_WachLatticeTwists_TorsionKernelSplitting_TorsionKernelProofs_SplitText
import Definitions.hex_54.hex_ef.Def_Formalism_WachLatticeTwists_TorsionKernelSplitting_TorsionKernelProofs_TheoremNFiveTopSplitOfSplit
import Definitions.hex_b5.hex_0a.Def_Formalism_WachLatticeTwists_TheoremNFiveSplit
import Definitions.hex_c9.hex_2a.Def_Formalism_WachLatticeTwists_CharacterSplitJumps_CharacterJumpProofs_TheoremNFiveTopSplitTb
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
open Formalism.NG Formalism.RepresentationBoundsCohomology.BR Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic Formalism.RepresentationBoundsCohomology.JS

theorem Formalism.RepresentationBoundsCohomology.JT.HZeroHypothesesJumps.toIn {ℓ : ℕ} [Fact ℓ.Prime] {D : InvariantsCohomologyData ℓ} {w : ℤ_[ℓ]ˣ} {m : ℕ} {J : Multiset ℤ}
    (h : HZeroHypothesesJumps D w m J) : HZeroHypotheses D w m (jumpsDualTwist J) := by sorry
