-- Prove2me | Theorems.hex_86.hex_cd.Thm_Formalism_MainNotions_SelectionLemmas_Pf_restLamDeg
-- name    : Formalism.MainNotions.SelectionLemmas.Pf.restLamDeg
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T20:45:03.896663+00:00
-- url     : https://prove2.me/theorems/86cd0147-047f-52cb-a956-99e6bf5e5dae
-- title:
--   Pf: rest Lam Deg
-- statement:
--   The Pf construction uses the rest Lam Deg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/BfamAtWLetterEq.lean#L126-L271
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/BfamAtWLetterEq.lean#L126-L271

import Definitions.hex_37.hex_63.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_RestLamOf
import Definitions.hex_f7.hex_36.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_DivMulSubLeDivSubDiv
import Definitions.hex_64.hex_63.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_DistAddTwoLeOfSameVec
import Definitions.hex_24.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_DiscriminantNonzeroModUniformiser
import Definitions.hex_9f.hex_51.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_BfamAtWLetterEq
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

theorem Formalism.MainNotions.SelectionLemmas.Pf.restLamDeg : RestLamDeg 1088 := by sorry
