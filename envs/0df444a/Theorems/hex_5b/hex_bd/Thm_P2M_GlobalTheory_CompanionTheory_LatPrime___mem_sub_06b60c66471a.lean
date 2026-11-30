-- Prove2me | Theorems.hex_5b.hex_bd.Thm_P2M_GlobalTheory_CompanionTheory_LatPrime___mem_sub_06b60c66471a
-- name    : P2M_GlobalTheory_CompanionTheory_LatPrime___mem_sub_06b60c66471a
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T20:30:35.62527+00:00
-- url     : https://prove2.me/theorems/5bbd83c1-90c2-563a-99a9-265a04316343
-- title:
--   P2 M Global Theory Companion Theory Lat Prime   mem sub 06b60c66471a: P2 M Global Theory Companion Theory Lat Prime   mem sub 06b60c66471a
-- statement:
--   The P2 M Global Theory Companion Theory Lat Prime   mem sub 06b60c66471a construction uses the P2 M Global Theory Companion Theory Lat Prime   mem sub 06b60c66471a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LatticeIdealIsPrime.lean#L61-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LatticeIdealIsPrime.lean#L61-L62

import Mathlib
import Definitions.hex_d4.hex_f1.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_LatDefs
import Definitions.hex_32.hex_b8.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_SplittingFieldLattices_GrSplit
import Definitions.hex_76.hex_21.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeIdealIsPrime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open DividedPowers CrystallineSemistableComparison.Pb
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LatPrime
variable {W B : Type} [CommRing W] [CommRing B] [Algebra ℚ B] (f : W →+* B) (ξ : W) (l M : ℕ)

theorem P2M_GlobalTheory_CompanionTheory_LatPrime___mem_sub_06b60c66471a (x : Lat.A f ξ l M) : Lat.ι f ξ l M x ∈ Lat.sub f ξ l M := by sorry

alias «GlobalTheory».«CompanionTheory».«LatPrime».«ι_mem_sub» := P2M_GlobalTheory_CompanionTheory_LatPrime___mem_sub_06b60c66471a
