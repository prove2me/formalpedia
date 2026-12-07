-- Prove2me | Theorems.hex_91.hex_0c.Thm_GlobalTheory_CompanionTheory_HalfTheta_class_one
-- name    : GlobalTheory.CompanionTheory.HalfTheta.class_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:01:28.568897+00:00
-- url     : https://prove2.me/theorems/910cbb77-4f7a-5a88-819e-5a1a0448de56
-- title:
--   Half Theta: class one
-- statement:
--   The Half Theta construction uses the class one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ImPosScaledUpperHalfPlane.lean#L82-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ImPosScaledUpperHalfPlane.lean#L82-L123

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

theorem GlobalTheory.CompanionTheory.HalfTheta.class_one {m : ℕ} (hm : 0 < m) {τ : ℂ} (hτ : 0 < τ.im) (x : ℕ) :
    HasSum (fun j : ℤ => (((x : ℤ) + m * j : ℤ) : ℂ) * ee ((((x : ℤ) + m * j : ℤ) : ℂ) ^ 2 * τ))
      ((-2 * I * τ) ^ (-(1 / 2 : ℂ)) * (2 * τ * m)⁻¹ * (m : ℂ)⁻¹ *
        (jacobiTheta₂' (x / m) (-1 / (2 * (m : ℂ) ^ 2 * τ)) / (2 * π * I))) := by sorry
