-- Prove2me | Theorems.hex_8c.hex_33.Thm_GlobalTheory_CompanionTheory_WaveMult_EigAct_Om_smul
-- name    : GlobalTheory.CompanionTheory.WaveMult.EigAct.Om_smul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T22:28:49.141812+00:00
-- url     : https://prove2.me/theorems/8c33d935-3d0a-5120-99ac-0f7b7e6e9ee8
-- title:
--   Eig Act: Om smul
-- statement:
--   The Eig Act construction uses the Om smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/KernelMultiplierOnEigenfunction.lean#L47-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/KernelMultiplierOnEigenfunction.lean#L47-L49

import Mathlib
import Definitions.hex_10.hex_68.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_WaveSt
import Definitions.hex_4a.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsMultOfFintype
import Definitions.hex_45.hex_14.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ActEqSumOfKernel
import Definitions.hex_aa.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EventuallyEqOfAgreeGLs
import Definitions.hex_ca.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KernelMultiplierOnEigenfunction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset
open scoped ContDiff ComplexConjugate InnerProductSpace
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC
open GlobalTheory.CompanionTheory.WaveMult
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WaveMult GlobalTheory.CompanionTheory.WaveMult.EigAct
variable {n : ℕ}
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

theorem GlobalTheory.CompanionTheory.WaveMult.EigAct.Om_smul (b : ℂ) (f : Mat n → V) : Om (b • f) = b • Om f := by sorry
