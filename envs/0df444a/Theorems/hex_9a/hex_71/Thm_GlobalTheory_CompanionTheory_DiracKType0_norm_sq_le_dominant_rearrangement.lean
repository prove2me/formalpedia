-- Prove2me | Theorems.hex_9a.hex_71.Thm_GlobalTheory_CompanionTheory_DiracKType0_norm_sq_le_dominant_rearrangement
-- name    : GlobalTheory.CompanionTheory.DiracKType0.norm_sq_le_dominant_rearrangement
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T18:51:04.102133+00:00
-- url     : https://prove2.me/theorems/9a71a413-aa5b-55c1-826a-47e527f36874
-- title:
--   Dirac KType0: norm sq le dominant rearrangement
-- statement:
--   The Dirac KType0 construction uses the norm sq le dominant rearrangement property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormSqLeDominantRearrangement.lean#L17-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormSqLeDominantRearrangement.lean#L17-L46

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

theorem GlobalTheory.CompanionTheory.DiracKType0.norm_sq_le_dominant_rearrangement (a : Fin n → ℝ) (π : Equiv.Perm (Fin n)) :
    Formalism.REAL.nsq (a + rhoV n ∘ π) ≤ nsq (domC a + rhoV n) := by sorry
