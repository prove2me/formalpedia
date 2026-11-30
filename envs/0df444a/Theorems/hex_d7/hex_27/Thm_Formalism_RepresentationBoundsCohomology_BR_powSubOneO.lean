-- Prove2me | Theorems.hex_d7.hex_27.Thm_Formalism_RepresentationBoundsCohomology_BR_powSubOneO
-- name    : Formalism.RepresentationBoundsCohomology.BR.powSubOneO
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T13:20:51.315317+00:00
-- url     : https://prove2.me/theorems/d7272bc9-cdd2-5596-812e-089c6f82d268
-- title:
--   BR: pow Sub One O
-- statement:
--   The BR construction uses the pow Sub One O property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/CoprimeLiftBounds/CoprimeLiftProofs/TheoremNFiveDeltaClause.lean#L118-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/CoprimeLiftBounds/CoprimeLiftProofs/TheoremNFiveDeltaClause.lean#L118-L121

import Definitions.hex_5f.hex_5c.Def_Formalism_WachLatticeTwists_CoprimeLiftBounds_WachTwistTheoremDeltaClause
import Definitions.hex_5f.hex_33.Def_Formalism_WachLatticeTwists_CoprimeLiftBounds_CoprimeLiftProofs_TheoremNFiveTopHolds
import Definitions.hex_37.hex_05.Def_Formalism_WachLatticeTwists_CoprimeLiftBounds_CoprimeLiftProofs_SelmerInjColumnPlace
import Definitions.hex_9a.hex_a8.Def_Formalism_CharacterColumnKernels_IdempotentNormalForms_LengthKerOfDetEqZero
import Definitions.hex_ab.hex_d7.Def_Formalism_WachLatticeTwists_CoprimeLiftBounds_CoprimeLiftProofs_TheoremNFiveDeltaClause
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
open Formalism.NG IsDiscreteValuationRing

theorem Formalism.RepresentationBoundsCohomology.BR.powSubOneO : StatPowSubOneO := by sorry
