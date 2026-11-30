-- Prove2me | Theorems.hex_b6.hex_1a.Thm_GlobalTheory_CompanionTheory_LatSpan_mem_span_of_mem_sub
-- name    : GlobalTheory.CompanionTheory.LatSpan.mem_span_of_mem_sub
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T20:28:47.765582+00:00
-- url     : https://prove2.me/theorems/b61a63fc-af67-5129-8006-9b8ddc2d0f8d
-- title:
--   Lat Span: mem span of mem sub
-- statement:
--   The Lat Span construction uses the mem span of mem sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MemLatticeSubIffSum.lean#L30-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MemLatticeSubIffSum.lean#L30-L75

import Mathlib
import Definitions.hex_d4.hex_f1.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_LatDefs
import Definitions.hex_32.hex_b8.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_SplittingFieldLattices_GrSplit
import Definitions.hex_4b.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemLatticeSubIffSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open DividedPowers CrystallineSemistableComparison.Pb
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LatSpan
variable {W B : Type} [CommRing W] [CommRing B] [Algebra ℚ B]

theorem GlobalTheory.CompanionTheory.LatSpan.mem_span_of_mem_sub (f : W →+* B) (ξ : W) (l M : ℕ) (x : B) (hx : x ∈ Lat.sub f ξ l M) :
    letI : Algebra W B := f.toAlgebra
    x ∈ Submodule.span W (Set.range (Lat.dpE f ξ l M)) := by sorry
