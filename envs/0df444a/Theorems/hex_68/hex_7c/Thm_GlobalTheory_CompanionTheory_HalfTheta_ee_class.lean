-- Prove2me | Theorems.hex_68.hex_7c.Thm_GlobalTheory_CompanionTheory_HalfTheta_ee_class
-- name    : GlobalTheory.CompanionTheory.HalfTheta.ee_class
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:01:32.078162+00:00
-- url     : https://prove2.me/theorems/687c3ff7-8f4b-5ec3-b897-5de8f70c0de5
-- title:
--   Half Theta: ee class
-- statement:
--   The Half Theta construction uses the ee class property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ImPosScaledUpperHalfPlane.lean#L24-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ImPosScaledUpperHalfPlane.lean#L24-L31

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

theorem GlobalTheory.CompanionTheory.HalfTheta.ee_class (x : ℕ) (j : ℤ) (m : ℕ) (τ : ℂ) :
    ee ((((x : ℤ) + m * j : ℤ) : ℂ) ^ 2 * τ) =
      ee ((x : ℂ) ^ 2 * τ) * jacobiTheta₂_term j (2 * m * x * τ) (2 * m ^ 2 * τ) := by sorry
