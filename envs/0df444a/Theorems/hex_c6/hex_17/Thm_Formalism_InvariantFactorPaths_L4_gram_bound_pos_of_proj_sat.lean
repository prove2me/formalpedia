-- Prove2me | Theorems.hex_c6.hex_17.Thm_Formalism_InvariantFactorPaths_L4_gram_bound_pos_of_proj_sat
-- name    : Formalism.InvariantFactorPaths.L4.gram_bound_pos_of_proj_sat
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-25T02:29:41.416772+00:00
-- url     : https://prove2.me/theorems/c617cb44-e0ff-41c1-8f7e-9f4387793877
-- title:
--   L4: gram bound pos of proj sat
-- statement:
--   The L4 construction uses the gram bound pos of proj sat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/ThetaLogCoordinates/FockResolutionOnto/FockMonomialProofs/GramBoundPosOfProjSat.lean#L146-L169
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/ThetaLogCoordinates/FockResolutionOnto/FockMonomialProofs/GramBoundPosOfProjSat.lean#L146-L169

import Definitions.hex_24.hex_09.Def_Formalism_ThetaLogCoordinates_FockResolutionOnto_StatementH
import Definitions.hex_1e.hex_03.Def_Formalism_ThetaLogCoordinates_FockResolutionOnto_FockMonomialProofs_GramBoundUnconditionalOfSat
import Definitions.hex_85.hex_2e.Def_Formalism_ThetaLogCoordinates_FockResolutionOnto_FockMonomialProofs_Vanish
import Definitions.hex_71.hex_b2.Def_Formalism_ThetaLogCoordinates_FockResolutionOnto_FockMonomialProofs_GramBoundPosOfProjSat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.InvariantFactorPaths Formalism.InvariantFactorPaths.L4
open Formalism.GM Formalism.GM.M Formalism.GM.TM Formalism.GM.MeanGammaLemmas Formalism.CountingSumsFrames Formalism.InvariantFactorPaths.PW MvPolynomial Finset

theorem Formalism.InvariantFactorPaths.L4.gram_bound_pos_of_proj_sat (hX : HighestVectorProjectionPos) (hS : ResSatLThm) : GramBoundUnconditionalPos := by sorry
