-- Prove2me | Theorems.hex_c0.hex_a5.Thm_Formalism_MainNotions_SelectionLemmas_Pf_restLamTau
-- name    : Formalism.MainNotions.SelectionLemmas.Pf.restLamTau
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T13:30:12.441373+00:00
-- url     : https://prove2.me/theorems/c0a58526-0043-5d66-8806-52510cf97753
-- title:
--   Pf: rest Lam Tau
-- statement:
--   The Pf construction uses the rest Lam Tau property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/LamMZero.lean#L326-L373
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/LamMZero.lean#L326-L373

import Definitions.hex_2a.hex_1e.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_LamImgApply
import Definitions.hex_49.hex_ae.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_FrameZeroStrictMono
import Definitions.hex_43.hex_9e.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_CoarseLabelFactorisation
import Definitions.hex_49.hex_16.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_LamMZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.SelectionLemmas.Pf
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.G.Joints.StandardMonomialSpace

theorem Formalism.MainNotions.SelectionLemmas.Pf.restLamTau : RestLamTau := by sorry
