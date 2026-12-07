-- Prove2me | Theorems.hex_95.hex_29.Thm_GlobalTheory_CompanionTheory_HalfTheta_im_pos_scaled_upper_half_plane
-- name    : GlobalTheory.CompanionTheory.HalfTheta.im_pos_scaled_upper_half_plane
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:01:31.928595+00:00
-- url     : https://prove2.me/theorems/9529e799-8296-58ad-b092-564b432720fc
-- title:
--   Half Theta: im pos scaled upper half plane
-- statement:
--   The Half Theta construction uses the im pos scaled upper half plane property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ImPosScaledUpperHalfPlane.lean#L33-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ImPosScaledUpperHalfPlane.lean#L33-L37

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

theorem GlobalTheory.CompanionTheory.HalfTheta.im_pos_scaled_upper_half_plane {m : ℕ} (hm : 0 < m) {τ : ℂ} (hτ : 0 < τ.im) : 0 < (2 * (m : ℂ) ^ 2 * τ).im := by sorry
