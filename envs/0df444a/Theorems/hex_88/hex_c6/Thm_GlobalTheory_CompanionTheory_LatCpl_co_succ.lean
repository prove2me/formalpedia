-- Prove2me | Theorems.hex_88.hex_c6.Thm_GlobalTheory_CompanionTheory_LatCpl_co_succ
-- name    : GlobalTheory.CompanionTheory.LatCpl.co_succ
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:48:27.069528+00:00
-- url     : https://prove2.me/theorems/88c62798-9ad2-5c13-a3da-73e949f4092e
-- title:
--   Lat Cpl: co succ
-- statement:
--   The Lat Cpl construction uses the co succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LatticeIsAdicComplete.lean#L147-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LatticeIsAdicComplete.lean#L147-L157

import Mathlib
import Definitions.hex_d4.hex_f1.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_LatDefs
import Definitions.hex_32.hex_b8.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_SplittingFieldLattices_GrSplit
import Definitions.hex_4b.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemLatticeSubIffSum
import Definitions.hex_8d.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeIsAdicComplete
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
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LatCpl
open CrystallineSemistableComparison.Pb.Lat
variable {W B : Type} [CommRing W] [CommRing B] [Algebra ℚ B] (f : W →+* B) (ξ : W) (l M : ℕ)

theorem GlobalTheory.CompanionTheory.LatCpl.co_succ {l : ℕ} (hl : l ≠ 0) (M i : ℕ) :
    (((l ^ M * (i + 1) : ℕ) : ℚ)) * co l M (i + 1) = co l M i := by sorry
