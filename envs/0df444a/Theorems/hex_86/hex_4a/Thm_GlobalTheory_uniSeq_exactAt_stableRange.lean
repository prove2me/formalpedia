-- Prove2me | Theorems.hex_86.hex_4a.Thm_GlobalTheory_uniSeq_exactAt_stableRange
-- name    : GlobalTheory.uniSeq_exactAt_stableRange
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T16:48:17.254684+00:00
-- url     : https://prove2.me/theorems/864a2050-a5e8-5af5-8fb7-1829bf631550
-- title:
--   Global Theory: uni Seq exact At stable Range
-- statement:
--   The Global Theory construction uses the uni Seq exact At stable Range property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/HomologicalStability/LinkExactnessStability/UnimodularSeqComplexExactAtOfAddStableRankLe.lean#L9-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/HomologicalStability/LinkExactnessStability/UnimodularSeqComplexExactAtOfAddStableRankLe.lean#L9-L11

import Mathlib
import Definitions.hex_48.hex_97.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_SubClosed
import Definitions.hex_07.hex_0b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TensorHomCubes_StabDirectedSystem
import Definitions.hex_ca.hex_57.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_HomologicalStability_LinkExactnessStability_ExactAtUnimodularSeqsOfAddStableRankLe
import Definitions.hex_22.hex_ff.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_HomologicalStability_LinkExactnessStability_UnimodularSeqComplexExactAtOfAddStableRankLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.SeqCx Matrix UpperTheory.V.KL
open GlobalTheory

theorem GlobalTheory.uniSeq_exactAt_stableRange : ∀ (R : Type) [CommRing R] (s : ℕ), StableRangeLe R s →
    ∀ m q : ℕ, q + s ≤ m → ExactAt (uniSeq R m) q := by sorry
