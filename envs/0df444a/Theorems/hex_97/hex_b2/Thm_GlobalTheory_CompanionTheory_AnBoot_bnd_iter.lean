-- Prove2me | Theorems.hex_97.hex_b2.Thm_GlobalTheory_CompanionTheory_AnBoot_bnd_iter
-- name    : GlobalTheory.CompanionTheory.AnBoot.bnd_iter
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T22:37:19.399249+00:00
-- url     : https://prove2.me/theorems/97b225bd-5686-52a8-8c21-be0bcb4dca4a
-- title:
--   An Boot: bnd iter
-- statement:
--   The An Boot construction uses the bnd iter property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UpdateLeUpdate.lean#L83-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UpdateLeUpdate.lean#L83-L104

import Mathlib
import Definitions.hex_9e.hex_c7.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_L2DecayOfCountEscape
import Definitions.hex_d2.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UpdateLeUpdate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial
open GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.AutomorphicForm
open PositivityTheory.Rg.Rs.An
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.AnBoot
variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem GlobalTheory.CompanionTheory.AnBoot.bnd_iter (hD : DiffStep) (hC : CtStep) {φ : AdelicGLn.AdelicGL K n → ℂ} (hφ : Nice φ)
    {r : ℕ} (h0 : 0 < r) (h1 : r < n) {p : ℂ[X]} {κ : ℝ} (hp : p.Monic) (hk : Kill r φ p)
    (hz : ∀ z, p.IsRoot z → ‖z‖ < Real.exp κ) {m : ℕ → ℝ} (h : Bnd φ m) (k : ℕ) :
    Bnd φ (Function.update m r (max (m r - k) κ)) := by sorry
