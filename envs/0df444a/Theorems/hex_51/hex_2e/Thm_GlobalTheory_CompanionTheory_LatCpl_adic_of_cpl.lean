-- Prove2me | Theorems.hex_51.hex_2e.Thm_GlobalTheory_CompanionTheory_LatCpl_adic_of_cpl
-- name    : GlobalTheory.CompanionTheory.LatCpl.adic_of_cpl
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:48:26.58478+00:00
-- url     : https://prove2.me/theorems/512ee5c6-e19c-5098-a52c-23eee19bb983
-- title:
--   Lat Cpl: adic of cpl
-- statement:
--   The Lat Cpl construction uses the adic of cpl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LatticeIsAdicComplete.lean#L114-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LatticeIsAdicComplete.lean#L114-L120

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

theorem GlobalTheory.CompanionTheory.LatCpl.adic_of_cpl {R : Type*} [CommRing R] (l : ℕ) (h : Cpl l R) : IsAdicComplete (Ideal.span {(l : R)}) R := by sorry
