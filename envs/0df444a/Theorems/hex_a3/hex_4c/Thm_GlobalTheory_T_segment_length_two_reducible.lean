-- Prove2me | Theorems.hex_a3.hex_4c.Thm_GlobalTheory_T_segment_length_two_reducible
-- name    : GlobalTheory.T.segment_length_two_reducible
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T01:25:28.141489+00:00
-- url     : https://prove2.me/theorems/a34c41b9-3751-500f-bfbb-557555e84f6e
-- title:
--   T: segment length two reducible
-- statement:
--   The T construction uses the segment length two reducible property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SegmentLengthTwoReducibleStatement.lean#L7-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SegmentLengthTwoReducibleStatement.lean#L7-L10

import Mathlib
import Definitions.hex_0e.hex_07.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SegmentLengthTwoReducible
import Mathlib
import Definitions.hex_bf.hex_78.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_SegmentRepresentation
import Definitions.hex_54.hex_83.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SegmentLengthTwoReducibleStatement
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.JHMult
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.segment_length_two_reducible : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (d : ℕ), 0 < d →
    ∀ σ : IrrRep (GL (Fin d) k), IsCuspidal σ.ρ →
      ¬ (multiProd (GlobalTheory.Published.consecBlocks 2 d) (segTerm σ.ρ 2)).IsIrreducible := by sorry
