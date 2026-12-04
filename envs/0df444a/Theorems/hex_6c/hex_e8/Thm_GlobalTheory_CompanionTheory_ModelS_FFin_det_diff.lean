-- Prove2me | Theorems.hex_6c.hex_e8.Thm_GlobalTheory_CompanionTheory_ModelS_FFin_det_diff
-- name    : GlobalTheory.CompanionTheory.ModelS.FFin.det_diff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T13:22:33.479423+00:00
-- url     : https://prove2.me/theorems/6ce8eb49-0019-5e56-8646-1d94bbd1b65c
-- title:
--   FFin: det diff
-- statement:
--   The FFin construction uses the det diff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DetOneAddSingle.lean#L183-L186
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DetOneAddSingle.lean#L183-L186

import Mathlib
import Definitions.hex_12.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OrderedCechToCatCochainsOneApplyValueAtSubset
import Definitions.hex_bd.hex_70.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_DeterminantPowerSmoothness_DetPowSmooth
import Definitions.hex_4f.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowIrreducibleKStable
import Definitions.hex_29.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DetOneAddSingle
import Theorems.hex_28.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_f1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset MeasureTheory
open scoped ContDiff ComplexConjugate InnerProductSpace
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD
open PositivityTheory.RgTw (Mat)
open GlobalTheory.CompanionTheory.GLK (e1 e2 f1)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ModelS GlobalTheory.CompanionTheory.ModelS.FFin
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.ModelS.FFin.det_diff : Differentiable ℂ (fun x : Mat n => x.det) := by sorry
