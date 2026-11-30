-- Prove2me | Theorems.hex_d1.hex_67.Thm_GlobalTheory_CompanionTheory_TwUnfold_lintegral_kernel_ne_top
-- name    : GlobalTheory.CompanionTheory.TwUnfold.lintegral_kernel_ne_top
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T22:26:56.169595+00:00
-- url     : https://prove2.me/theorems/d167e342-2d07-5af5-9366-bbe0956e6952
-- title:
--   Tw Unfold: lintegral kernel ne top
-- statement:
--   The Tw Unfold construction uses the lintegral kernel ne top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LintegralKernelNeTop.lean#L171-L214
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LintegralKernelNeTop.lean#L171-L214

import Mathlib
import Definitions.hex_8f.hex_67.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_QuotIntegralZero
import Definitions.hex_e1.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralTsumEnormNeTop
import Definitions.hex_ce.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralKernelNeTop
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Function PositivityTheory.Rg.Tf.Loc
open scoped ENNReal Pointwise
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TwUnfold
variable {G R C : Type*} [Group G] [Group R]
  {ι : R →* G} {θ : Monoid.End G} {θR : Monoid.End R} {cls : R → C} {rep : C → R}

theorem GlobalTheory.CompanionTheory.TwUnfold.lintegral_kernel_ne_top [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [Countable R]
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [μ.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts μ]
    (hθ : ∀ r, ι (θR r) = θ (ι r)) {Fd K : Set G} (hFd : IsFundamentalDomain ι.range Fd μ) (hK : IsCompact K)
    {χ φ : G → ℂ} (hχb : ∀ x, ‖χ x‖ ≤ 1) (hχi : ∀ r x, χ (ι r * x) = χ x)
    (hχK : ∀ x, χ x ≠ 0 → ∃ r, ∃ k ∈ K, x = ι r * k) {B : ℝ} (hφb : ∀ g, ‖φ g‖ ≤ B)
    (hfin : {d | ∃ x ∈ K, φ (twConj θ x (ι d)) ≠ 0}.Finite) :
    ∫⁻ x in Fd, ∑' d : R, ‖χ x * φ (twConj θ x (ι d))‖ₑ ∂μ ≠ ∞ := by sorry
