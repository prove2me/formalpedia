-- Prove2me | Theorems.hex_61.hex_d3.Thm_GlobalTheory_T_seqChain_boundary_comp_boundary_apply
-- name    : GlobalTheory.T.seqChain_boundary_comp_boundary_apply
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T15:28:09.775954+00:00
-- url     : https://prove2.me/theorems/61d39dc5-953e-4b9f-97af-33f6501b872c
-- title:
--   T: seq Chain boundary comp boundary apply
-- statement:
--   The T construction uses the seq Chain boundary comp boundary apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/HomologicalStability/LinkExactnessStability/SeqChainBoundaryCompBoundaryApply.lean#L65-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/HomologicalStability/LinkExactnessStability/SeqChainBoundaryCompBoundaryApply.lean#L65-L71

import Mathlib
import Definitions.hex_48.hex_97.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_SubClosed
import Definitions.hex_13.hex_1a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_HomologicalStability_LinkExactnessStability_SeqChainBoundaryCompBoundaryApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.SeqCx Matrix
open GlobalTheory.SeqCx Matrix

theorem GlobalTheory.T.seqChain_boundary_comp_boundary_apply : ∀ (V : Type) (c : List V →₀ ℤ), bd V (bd V c) = 0 := by sorry
