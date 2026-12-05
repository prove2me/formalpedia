-- Prove2me | Theorems.hex_61.hex_dc.Thm_GlobalTheory_CompanionTheory_GE_Step_grT_comm
-- name    : GlobalTheory.CompanionTheory.GE.Step.grT_comm
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T20:55:59.944914+00:00
-- url     : https://prove2.me/theorems/61dc41eb-b747-54d4-8a51-79e832015eee
-- title:
--   Step: gr T comm
-- statement:
--   The Step construction uses the gr T comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TwistSmulHomApp.lean#L77-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TwistSmulHomApp.lean#L77-L87

import Mathlib
import Definitions.hex_e1.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UniformVanishing
import Definitions.hex_a3.hex_54.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistSmulHomApp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GE GlobalTheory.CompanionTheory.GE.Step
variable {X : Scheme.{0}} {P : X.Modules}

theorem GlobalTheory.CompanionTheory.GE.Step.grT_comm {S : ℕ → Subobject P} (hS : ∀ e, S (e + 1) ≤ S e) {r s : Γ(X, ⊤)}
    (hr : MapsDown S r) (hs : MapsDown S s) (e : ℕ) :
    grT hS hr e ≫ grT hS hs (e + 1) = grT hS hs e ≫ grT hS hr (e + 1) := by sorry
