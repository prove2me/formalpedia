-- Prove2me | Theorems.hex_a2.hex_20.Thm_GlobalTheory_CompanionTheory_SuperHomot_setIntegral_fderiv_eq_zero
-- name    : GlobalTheory.CompanionTheory.SuperHomot.setIntegral_fderiv_eq_zero
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T22:24:33.178106+00:00
-- url     : https://prove2.me/theorems/a220ef9c-d772-5f86-9b72-4c54d5c4dda5
-- title:
--   Super Homot: set Integral fderiv eq zero
-- statement:
--   The Super Homot construction uses the set Integral fderiv eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PositiveConeHomotopy.lean#L13-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PositiveConeHomotopy.lean#L13-L51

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

theorem GlobalTheory.CompanionTheory.SuperHomot.setIntegral_fderiv_eq_zero {U C : Set (I → ℝ)} (hU : IsOpen U) (hCU : C ⊆ U) (hC : IsCompact C)
    (b : (I → ℝ) → ℂ) (hb : ContDiffOn ℝ 1 b U)
    (hz : ∀ v ∈ U, v ∉ C → ∀ᶠ w in nhds v, b w = 0) (w : I → ℝ) :
    ∫ v in C, fderiv ℝ b v w = 0 := by sorry
