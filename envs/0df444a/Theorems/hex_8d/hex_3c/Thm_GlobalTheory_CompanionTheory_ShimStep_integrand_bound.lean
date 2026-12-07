-- Prove2me | Theorems.hex_8d.hex_3c.Thm_GlobalTheory_CompanionTheory_ShimStep_integrand_bound
-- name    : GlobalTheory.CompanionTheory.ShimStep.integrand_bound
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:02:26.131585+00:00
-- url     : https://prove2.me/theorems/8d3c9bed-8ced-52ff-8edc-c91f625f2373
-- title:
--   Shim Step: integrand bound
-- statement:
--   The Shim Step construction uses the integrand bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MeasurableSetTranslate.lean#L159-L243
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MeasurableSetTranslate.lean#L159-L243

import Mathlib
import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_6a.hex_83.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MeasurableSetTranslate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperHalfPlane hiding I
open MeasureTheory Complex CongruenceSubgroup Filter Topology
open scoped MatrixGroups ModularForm Modular ComplexConjugate Real
open Ad3 Ad3.S
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ShimStep

theorem GlobalTheory.CompanionTheory.ShimStep.integrand_bound (hPR : PR) (L k ν : ℕ) (hL : 0 < L) (hν : ν ≤ 1) (β : ℍ → ℝ)
    (hβ : ∀ z, 0 ≤ β z ∧ β z ≤ 1) (U : Set ℍ) (hU : ∀ z, β z ≠ 0 → z ∈ U) (f t : ℍ → ℂ)
    (Es : ℂ → ℂ → ℂ) (hth : ∃ C : ℝ, ∀ z : ℍ, ‖t z‖ ≤ C * z.im ^ (-((ν : ℝ) + 1) / 2))
    (hEs : ∀ b : ℝ, ∃ (C : ℝ) (A : ℕ), ∀ s v : ℂ, 1 / 4 < s.re → s.re ≤ b → 0 < v.im →
      ‖Es s v‖ ≤ C * Real.exp (C * s.im ^ 2) * (v.im ^ A + v.im⁻¹ ^ A)) (b : ℝ) :
    ∃ (C : ℝ) (A : ℕ), 0 ≤ C ∧ ∀ (s : ℂ) (z : ℍ), 1 / 4 < s.re → s.re ≤ b →
      ‖(β z : ℂ) * (f z * conj (t z) * pref L k ν s z * Es s (-1 / (z : ℂ) / (L : ℂ)))‖ ≤
        C * Real.exp (C * s.im ^ 2) * U.indicator (fun z => ‖f z‖ * Ht z ^ A) z := by sorry
