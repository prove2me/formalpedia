-- Prove2me | Theorems.hex_59.hex_c4.Thm_GlobalTheory_CompanionTheory_DiracKType0_dirac_inequality_k_types
-- name    : GlobalTheory.CompanionTheory.DiracKType0.dirac_inequality_k_types
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T18:51:06.309931+00:00
-- url     : https://prove2.me/theorems/59c4ce0f-dd6e-5f08-ab0a-068de1470cd3
-- title:
--   Dirac KType0: dirac inequality k types
-- statement:
--   The Dirac KType0 construction uses the dirac inequality k types property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormSqLeDominantRearrangement.lean#L203-L232
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormSqLeDominantRearrangement.lean#L203-L232

import Mathlib
import Definitions.hex_ef.hex_9b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_DiracOfDiracZeroModule
import Definitions.hex_0a.hex_87.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CliffordHighestWeightVector
import Definitions.hex_80.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DiracKHolds
import Definitions.hex_45.hex_40.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormSqLeDominantRearrangement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DiracKType0
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD GlobalTheory.CompanionTheory.RealCount GlobalTheory.CompanionTheory.RealCount.InjHw GlobalTheory.CompanionTheory.DiracK
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.DiracKType0.dirac_inequality_k_types : DiracInequalityWithoutSplitComponent := by sorry
