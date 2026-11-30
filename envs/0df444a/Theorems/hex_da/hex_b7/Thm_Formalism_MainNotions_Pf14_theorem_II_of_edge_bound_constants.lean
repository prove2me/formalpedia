-- Prove2me | Theorems.hex_da.hex_b7.Thm_Formalism_MainNotions_Pf14_theorem_II_of_edge_bound_constants
-- name    : Formalism.MainNotions.Pf14.theorem_II_of_edge_bound_constants
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T20:43:22.112069+00:00
-- url     : https://prove2.me/theorems/dab7df66-f88a-51e9-a1eb-6ae956c471a1
-- title:
--   Pf14: theorem II of edge bound constants
-- statement:
--   The Pf14 construction uses the theorem II of edge bound constants property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ScaleEdges/TheoremIIOfEdgeBoundConstants.lean#L76-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ScaleEdges/TheoremIIOfEdgeBoundConstants.lean#L76-L83

import Definitions.hex_b5.hex_83.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_ManyEdges
import Definitions.hex_9f.hex_69.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_TheoremIIOfEdgeBoundConstants
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Pf14
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility

theorem Formalism.MainNotions.Pf14.theorem_II_of_edge_bound_constants (D : Formalism.BasicNotions.D7) (CLa Ck Crk Cdeg CLa' CD Csz CH CE C6 C18 : ℝ)
    (hME : ManyEdges) (hS7 : S7) (hAsm : Asm) (hNum : Num)
    (hA : tableLineDegreeFive.admitted D CLa Ck Crk Cdeg) (h14a : SourceCleaning.aux₃ D CLa' CD Csz) (h14b : PlaneGramData.aux₃ D CH CE C6 C18)
    (hR : RestEdge D CLa Ck Crk Cdeg CLa' CD Csz CH CE C6 C18) : tableLineDegreeFive.ConclusionE D := by sorry
