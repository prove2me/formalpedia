-- Prove2me | Theorems.hex_85.hex_9f.Thm_GlobalTheory_PrinTwo_Dilation_pairwiseDisjoint_of_cover
-- name    : GlobalTheory.PrinTwo.Dilation.pairwiseDisjoint_of_cover
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T09:58:31.026982+00:00
-- url     : https://prove2.me/theorems/859f9141-c4d6-4a85-9f39-eb291c6509e0
-- title:
--   Dilation: pairwise Disjoint of cover
-- statement:
--   The Dilation construction uses the pairwise Disjoint of cover property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DilationDifferenceMemSpan.lean#L88-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DilationDifferenceMemSpan.lean#L88-L93

import Mathlib
import Definitions.hex_76.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WEMulNUMulTD
import Definitions.hex_f2.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DilationDifferenceMemSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel MeasureTheory
open scoped Pointwise
open GlobalTheory GlobalTheory.PrinTwo GlobalTheory.PrinTwo.Dilation
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.PrinTwo.Dilation.pairwiseDisjoint_of_cover {s : kˣ} {Q : Finset (Set k)} (hQ : ∀ B ∈ Q, ∃ c : k, B = ball c s) :
    (↑Q : Set (Set k)).PairwiseDisjoint id := by sorry
