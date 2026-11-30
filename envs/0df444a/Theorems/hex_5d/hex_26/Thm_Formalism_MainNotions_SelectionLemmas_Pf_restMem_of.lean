-- Prove2me | Theorems.hex_5d.hex_26.Thm_Formalism_MainNotions_SelectionLemmas_Pf_restMem_of
-- name    : Formalism.MainNotions.SelectionLemmas.Pf.restMem_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T20:45:34.92282+00:00
-- url     : https://prove2.me/theorems/5d2658c3-3bff-5ab1-8cb2-e79d98127623
-- title:
--   Pf: rest Mem of
-- statement:
--   The Pf construction uses the rest Mem of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/M0LeBwOfIsW.lean#L235-L237
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/M0LeBwOfIsW.lean#L235-L237

import Definitions.hex_65.hex_a8.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_DiscPowerMonomialDegreeAtW
import Definitions.hex_15.hex_a4.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_M0LeBwOfIsW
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

theorem Formalism.MainNotions.SelectionLemmas.Pf.restMem_of (D : Formalism.BasicNotions.D7) (hAdm : AdmB D) : RestMem 1088 := by sorry
