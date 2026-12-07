-- Prove2me | Theorems.hex_6e.hex_37.Thm_GlobalTheory_CompanionTheory_HalfTheta_term_dual
-- name    : GlobalTheory.CompanionTheory.HalfTheta.term_dual
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:01:29.495469+00:00
-- url     : https://prove2.me/theorems/6e3750ee-c09d-5a2c-bd64-724ca4b3ba92
-- title:
--   Half Theta: term dual
-- statement:
--   The Half Theta construction uses the term dual property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ImPosScaledUpperHalfPlane.lean#L125-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ImPosScaledUpperHalfPlane.lean#L125-L133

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

theorem GlobalTheory.CompanionTheory.HalfTheta.term_dual {m : ℕ} (hm : 0 < m) {τ : ℂ} (hτ : τ ≠ 0) (x : ℕ) (n : ℤ) :
    jacobiTheta₂_term n ((x : ℂ) / m) (-1 / (2 * (m : ℂ) ^ 2 * τ)) =
      ee ((n : ℂ) * x / m) * ee (-((n : ℂ) ^ 2 / (4 * (m : ℂ) ^ 2 * τ))) := by sorry
