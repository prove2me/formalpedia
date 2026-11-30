-- Prove2me | Theorems.hex_78.hex_a5.Thm_GlobalTheory_CompanionTheory_SuperHomot_fderiv_b
-- name    : GlobalTheory.CompanionTheory.SuperHomot.fderiv_b
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T22:24:13.323989+00:00
-- url     : https://prove2.me/theorems/78a5bf17-9971-5e64-bb7e-4472a62ce9ee
-- title:
--   Super Homot: fderiv b
-- statement:
--   The Super Homot construction uses the fderiv b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PositiveConeHomotopy.lean#L151-L177
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PositiveConeHomotopy.lean#L151-L177

import Mathlib
import Definitions.hex_73.hex_47.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_SymZeroCommFrame
import Definitions.hex_fc.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PositiveConeHomotopy
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open scoped ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SuperHomot
variable {I : Type} [Fintype I] [DecidableEq I]
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
set_option maxHeartbeats 1000000

theorem GlobalTheory.CompanionTheory.SuperHomot.fderiv_b (K : (I → ℝ) × (I → ℝ) → (V →L[ℂ] V)) (A : V →L[ℂ] V) (c : I → (V →L[ℂ] V))
    (o v w : I → ℝ) (s : ℝ) (hK : DifferentiableAt ℝ K (path o s v)) :
    fderiv ℝ (fun v => trL (A * (∑ j, (v - o) j • c j) * K (path o s v))) v w =
      trL (A * (∑ j, w j • c j) * K (path o s v)) +
        trL (A * (∑ j, (v - o) j • c j) * fderiv ℝ K (path o s v) (s • w, w)) := by sorry
