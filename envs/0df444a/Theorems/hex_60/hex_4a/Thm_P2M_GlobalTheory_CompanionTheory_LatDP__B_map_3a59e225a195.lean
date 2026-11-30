-- Prove2me | Theorems.hex_60.hex_4a.Thm_P2M_GlobalTheory_CompanionTheory_LatDP__B_map_3a59e225a195
-- name    : P2M_GlobalTheory_CompanionTheory_LatDP__B_map_3a59e225a195
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T20:31:00.26631+00:00
-- url     : https://prove2.me/theorems/604aadba-b6a8-5f7a-b371-9d3e0e8179d5
-- title:
--   P2 M Global Theory Companion Theory Lat DP  B map 3a59e225a195: P2 M Global Theory Companion Theory Lat DP  B map 3a59e225a195
-- statement:
--   The P2 M Global Theory Companion Theory Lat DP  B map 3a59e225a195 construction uses the P2 M Global Theory Companion Theory Lat DP  B map 3a59e225a195 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LatticeIsDPMorphismOfCompat.lean#L9-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LatticeIsDPMorphismOfCompat.lean#L9-L19

import Mathlib
import Definitions.hex_d4.hex_f1.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_LatDefs
import Definitions.hex_32.hex_b8.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_SplittingFieldLattices_GrSplit
import Definitions.hex_c1.hex_16.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeIsDPMorphismOfCompat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open DividedPowers CrystallineSemistableComparison.Pb
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LatDP

theorem P2M_GlobalTheory_CompanionTheory_LatDP__B_map_3a59e225a195 {W B W' B' : Type} [CommRing W] [CommRing B] [Algebra ℚ B] [CommRing W'] [CommRing B']
    [Algebra ℚ B'] (f : W →+* B) (ξ : W) (f' : W' →+* B') (ξ' : W') (g : B →+* B') {y : B}
    (hy : y ∈ Lat.IB f ξ) (hy' : g y ∈ Lat.IB f' ξ') (n : ℕ) :
    g ((Lat.γB f ξ).dpow n y) = (Lat.γB f' ξ').dpow n (g y) := by sorry

alias «GlobalTheory».«CompanionTheory».«LatDP».«γB_map» := P2M_GlobalTheory_CompanionTheory_LatDP__B_map_3a59e225a195
