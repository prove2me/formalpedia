-- Prove2me | Theorems.hex_86.hex_06.Thm_GlobalTheory_T_GL_transitive_splitSet_of_stableRangeLe
-- name    : GlobalTheory.T.GL_transitive_splitSet_of_stableRangeLe
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T15:51:01.227497+00:00
-- url     : https://prove2.me/theorems/860642d8-1461-5e11-a3b8-b0f20061800a
-- title:
--   T: GL transitive split Set of stable Range Le
-- statement:
--   The T construction uses the GL transitive split Set of stable Range Le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/HomologicalStability/LinkExactnessStability/GLTransitiveSplitSetOfStableRangeLe.lean#L339-L341
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/HomologicalStability/LinkExactnessStability/GLTransitiveSplitSetOfStableRangeLe.lean#L339-L341

import Mathlib
import Definitions.hex_7b.hex_42.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_MemSplitSeqIff
import Definitions.hex_75.hex_9d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PublishedTheorems_KAcyclicHomology
import Definitions.hex_74.hex_4b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_HomologicalStability_LinkExactnessStability_ExistsGLSplitSeqStandardOfStableRangeLe
import Definitions.hex_00.hex_9e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_HomologicalStability_LinkExactnessStability_GLTransitiveSplitSetOfStableRangeLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits GlobalTheory.HomStab GlobalTheory.SeqCx UpperTheory.V.KL
open CategoryTheory CategoryTheory.Limits GlobalTheory.HomStab GlobalTheory.SeqCx UpperTheory.V.KL

theorem GlobalTheory.T.GL_transitive_splitSet_of_stableRangeLe : ∀ (R : Type) [CommRing R] (s : ℕ), StableRangeLe R s → ∀ (n p : ℕ) (h : p ≤ n), p + s ≤ n → ∀ y : SplitSet R n p, ∃ g : GL (Fin n) R, g • stdSeq R n p h = y := by sorry
