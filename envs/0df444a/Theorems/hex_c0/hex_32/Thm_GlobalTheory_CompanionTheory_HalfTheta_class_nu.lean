-- Prove2me | Theorems.hex_c0.hex_32.Thm_GlobalTheory_CompanionTheory_HalfTheta_class_nu
-- name    : GlobalTheory.CompanionTheory.HalfTheta.class_nu
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:01:18.828388+00:00
-- url     : https://prove2.me/theorems/c032b14e-9d22-5a39-80c0-c65a97553686
-- title:
--   Half Theta: class nu
-- statement:
--   The Half Theta construction uses the class nu property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ImPosScaledUpperHalfPlane.lean#L135-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ImPosScaledUpperHalfPlane.lean#L135-L166

import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_7b.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ImPosScaledUpperHalfPlane
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Ad3 Ad3.S
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HalfTheta
open Complex
open scoped Real

theorem GlobalTheory.CompanionTheory.HalfTheta.class_nu {m ν : ℕ} (hm : 0 < m) (hν : ν ≤ 1) {τ : ℂ} (hτ : 0 < τ.im) (x : ℕ) :
    ∃ R : ℂ,
      HasSum (fun j : ℤ => (((x : ℤ) + m * j : ℤ) : ℂ) ^ ν * ee ((((x : ℤ) + m * j : ℤ) : ℂ) ^ 2 * τ))
        ((-2 * I * τ) ^ (-(1 / 2 : ℂ)) * ((2 * τ * m) ^ ν)⁻¹ * (m : ℂ)⁻¹ * R) ∧
      HasSum (fun n : ℤ => (n : ℂ) ^ ν * (ee ((n : ℂ) * x / m) * ee (-((n : ℂ) ^ 2 / (4 * (m : ℂ) ^ 2 * τ))))) R := by sorry
