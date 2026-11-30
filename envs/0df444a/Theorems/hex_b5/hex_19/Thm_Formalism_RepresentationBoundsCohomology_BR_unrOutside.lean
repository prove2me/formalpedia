-- Prove2me | Theorems.hex_b5.hex_19.Thm_Formalism_RepresentationBoundsCohomology_BR_unrOutside
-- name    : Formalism.RepresentationBoundsCohomology.BR.unrOutside
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:47:19.22966+00:00
-- url     : https://prove2.me/theorems/b5193c89-72a9-5bb2-8315-180c471d958e
-- title:
--   BR: unr Outside
-- statement:
--   The BR construction uses the unr Outside property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/CoprimeLiftBounds/CoprimeLiftProofs/SmulYGenEqZero.lean#L108-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/CoprimeLiftBounds/CoprimeLiftProofs/SmulYGenEqZero.lean#L108-L130

import Definitions.hex_74.hex_62.Def_Formalism_WachLatticeTwists_CoprimeLiftBounds_CoprimeLiftProofs_ImportsAlt
import Definitions.hex_59.hex_d7.Def_Formalism_WachLatticeTwists_CoprimeLiftBounds_CoprimeLiftProofs_SmulYGenEqZero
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

theorem Formalism.RepresentationBoundsCohomology.BR.unrOutside : StatUnrOutside := by sorry
