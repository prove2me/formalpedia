-- Prove2me | Theorems.hex_c2.hex_cb.Thm_GlobalTheory_CompanionTheory_GelLevi_fderiv_of_left
-- name    : GlobalTheory.CompanionTheory.GelLevi.fderiv_of_left
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T22:00:00.67508+00:00
-- url     : https://prove2.me/theorems/c2cbdda5-d8c4-5a7a-b8ba-b5eee2d81a55
-- title:
--   Gel Levi: fderiv of left
-- statement:
--   The Gel Levi construction uses the fderiv of left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GelfandOperatorNormal.lean#L221-L224
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GelfandOperatorNormal.lean#L221-L224

import Mathlib
import Definitions.hex_73.hex_47.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_SymZeroCommFrame
import Definitions.hex_ea.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryMemGLs
import Definitions.hex_56.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GelfandOperatorNormal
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
open scoped ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GelLevi
open GlobalTheory.CompanionTheory.RCalc (Pw)
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem GlobalTheory.CompanionTheory.GelLevi.fderiv_of_left (A : E →L[ℝ] E) {x : E → F} {g : E} (hd : DifferentiableAt ℝ x (A g))
    (e : (fun y => x (A y)) =ᶠ[nhds g] x) (v : E) : fderiv ℝ x g v = fderiv ℝ x (A g) (A v) := by sorry
