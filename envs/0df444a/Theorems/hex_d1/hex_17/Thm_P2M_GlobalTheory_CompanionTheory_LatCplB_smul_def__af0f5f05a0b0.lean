-- Prove2me | Theorems.hex_d1.hex_17.Thm_P2M_GlobalTheory_CompanionTheory_LatCplB_smul_def__af0f5f05a0b0
-- name    : P2M_GlobalTheory_CompanionTheory_LatCplB_smul_def__af0f5f05a0b0
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T20:52:18.899202+00:00
-- url     : https://prove2.me/theorems/d1176a31-4fd5-5316-9804-2c3a1a0dde22
-- title:
--   P2 M Global Theory Companion Theory Lat Cpl B smul def  af0f5f05a0b0: P2 M Global Theory Companion Theory Lat Cpl B smul def  af0f5f05a0b0
-- statement:
--   The P2 M Global Theory Companion Theory Lat Cpl B smul def  af0f5f05a0b0 construction uses the P2 M Global Theory Companion Theory Lat Cpl B smul def  af0f5f05a0b0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LatticeIsAdicCompleteL.lean#L29-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LatticeIsAdicCompleteL.lean#L29-L29

import Mathlib
import Definitions.hex_d4.hex_f1.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_LatDefs
import Definitions.hex_32.hex_b8.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_SplittingFieldLattices_GrSplit
import Definitions.hex_4b.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemLatticeSubIffSum
import Definitions.hex_04.hex_23.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeIsAdicCompleteL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open DividedPowers CrystallineSemistableComparison.Pb
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LatCplB
open Lat
variable {W B : Type} [CommRing W] [CommRing B] [Algebra ℚ B] (f : W →+* B) (ξ : W) (l M : ℕ)

theorem P2M_GlobalTheory_CompanionTheory_LatCplB_smul_def__af0f5f05a0b0 (u : W) (x : A f ξ l M) : u • x = ofW f ξ l M u * x := by sorry

alias «GlobalTheory».«CompanionTheory».«LatCplB».«smul_def'» := P2M_GlobalTheory_CompanionTheory_LatCplB_smul_def__af0f5f05a0b0
