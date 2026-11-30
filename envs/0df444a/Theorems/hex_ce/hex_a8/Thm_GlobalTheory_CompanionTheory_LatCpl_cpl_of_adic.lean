-- Prove2me | Theorems.hex_ce.hex_a8.Thm_GlobalTheory_CompanionTheory_LatCpl_cpl_of_adic
-- name    : GlobalTheory.CompanionTheory.LatCpl.cpl_of_adic
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T20:48:14.405832+00:00
-- url     : https://prove2.me/theorems/cea8a3a4-6957-5a32-a460-97a540367ba3
-- title:
--   Lat Cpl: cpl of adic
-- statement:
--   The Lat Cpl construction uses the cpl of adic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LatticeIsAdicComplete.lean#L96-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LatticeIsAdicComplete.lean#L96-L112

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

theorem GlobalTheory.CompanionTheory.LatCpl.cpl_of_adic {R : Type*} [CommRing R] (l : ℕ) (h : IsAdicComplete (Ideal.span {(l : R)}) R) : Cpl l R := by sorry
