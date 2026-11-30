-- Prove2me | Theorems.hex_70.hex_78.Thm_GlobalTheory_CompanionTheory_LatVal_f_mem_IB
-- name    : GlobalTheory.CompanionTheory.LatVal.f_mem_IB
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T20:28:29.51713+00:00
-- url     : https://prove2.me/theorems/70786ceb-cd1b-549c-aea8-3512d0bd40ba
-- title:
--   Lat Val: f mem IB
-- statement:
--   The Lat Val construction uses the f mem IB property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LatticeIdealQuotientChain.lean#L11-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LatticeIdealQuotientChain.lean#L11-L11

import Mathlib
import Definitions.hex_d4.hex_f1.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_LatDefs
import Definitions.hex_32.hex_b8.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_SplittingFieldLattices_GrSplit
import Definitions.hex_31.hex_45.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeIdealQuotientChain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open DividedPowers CrystallineSemistableComparison.Pb
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LatVal
variable {W B : Type} [CommRing W] [CommRing B] [Algebra ℚ B] (f : W →+* B) (ξ : W) (l M : ℕ)

theorem GlobalTheory.CompanionTheory.LatVal.f_mem_IB : f ξ ∈ Lat.IB f ξ := by sorry
