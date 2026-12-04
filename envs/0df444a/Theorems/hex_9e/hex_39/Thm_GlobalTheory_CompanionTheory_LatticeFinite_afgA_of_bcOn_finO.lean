-- Prove2me | Theorems.hex_9e.hex_39.Thm_GlobalTheory_CompanionTheory_LatticeFinite_afgA_of_bcOn_finO
-- name    : GlobalTheory.CompanionTheory.LatticeFinite.afgA_of_bcOn_finO
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T14:36:47.333499+00:00
-- url     : https://prove2.me/theorems/9e396afd-33c3-5dea-ad71-c0934eac9bf3
-- title:
--   Lattice Finite: afg A of bc On fin O
-- statement:
--   The Lattice Finite construction uses the afg A of bc On fin O property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsFgPullSqC.lean#L86-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsFgPullSqC.lean#L86-L118

import Mathlib
import Definitions.hex_37.hex_7c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_SplittingFieldLattices_BasisB
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_14.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlmostFinitelyGeneratedSerreClassStatement
import Definitions.hex_d6.hex_01.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ScalarMultiplicationShiftsFiltrationStatement
import Definitions.hex_dc.hex_06.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GradedSplittingOverLatticeBaseStatement
import Definitions.hex_f3.hex_40.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsFgPullSqC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LatticeFinite
universe u v u' v'

theorem GlobalTheory.CompanionTheory.LatticeFinite.afgA_of_bcOn_finO : BcOn False → FinO → AfgA := by sorry
