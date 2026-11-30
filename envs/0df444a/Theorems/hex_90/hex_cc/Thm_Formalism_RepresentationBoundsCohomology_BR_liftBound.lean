-- Prove2me | Theorems.hex_90.hex_cc.Thm_Formalism_RepresentationBoundsCohomology_BR_liftBound
-- name    : Formalism.RepresentationBoundsCohomology.BR.liftBound
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:52:18.377079+00:00
-- url     : https://prove2.me/theorems/90cc1dca-f797-403b-9f71-a6b0a3f15903
-- title:
--   BR: lift Bound
-- statement:
--   The BR construction uses the lift Bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/CoprimeLiftBounds/CoprimeLiftProofs/LiftBound.lean#L37-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/CoprimeLiftBounds/CoprimeLiftProofs/LiftBound.lean#L37-L50

import Definitions.hex_59.hex_d7.Def_Formalism_WachLatticeTwists_CoprimeLiftBounds_CoprimeLiftProofs_SmulYGenEqZero
import Definitions.hex_3d.hex_cd.Def_Formalism_WachLatticeTwists_CoprimeLiftBounds_CoprimeLiftProofs_LiftBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.BR
open Formalism.NG

theorem Formalism.RepresentationBoundsCohomology.BR.liftBound : StatLiftBound := by sorry
