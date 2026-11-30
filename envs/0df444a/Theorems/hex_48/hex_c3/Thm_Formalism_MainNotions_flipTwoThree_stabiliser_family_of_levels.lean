-- Prove2me | Theorems.hex_48.hex_c3.Thm_Formalism_MainNotions_flipTwoThree_stabiliser_family_of_levels
-- name    : Formalism.MainNotions.flipTwoThree.stabiliser_family_of_levels
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T07:11:34.144624+00:00
-- url     : https://prove2.me/theorems/48c37044-d315-57e8-919b-60ac61e4238c
-- title:
--   flip Two Three: stabiliser family of levels
-- statement:
--   The flip Two Three construction uses the stabiliser family of levels property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/JointsL.lean#L1198-L1200
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/JointsL.lean#L1198-L1200

import Definitions.hex_e2.hex_92.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsF
import Definitions.hex_bb.hex_56.Def_Formalism_SharpRestriction_GlobalSchurBounds_QuadraticLogDerivCongr
import Definitions.hex_9c.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_Chosen
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_de.hex_f6.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory
open Formalism.BasicNotions Formalism.MainNotions

theorem Formalism.MainNotions.flipTwoThree.stabiliser_family_of_levels {eps : ℝ} (Fm : FamP eps) (C₄ C₅ C3 : ℝ) (h : UnusedSlot33.ConclusionOnFamily Fm C₄ C₅)
    (h24 : StandardLattice.FamilyPartFour Fm C3) : flipTwoThree.admF3 Fm := by sorry
