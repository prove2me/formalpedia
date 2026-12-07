-- Prove2me | Theorems.hex_ca.hex_ac.Thm_GlobalTheory_CompanionTheory_DoubleTate_quasiCharExponent_eq_zero
-- name    : GlobalTheory.CompanionTheory.DoubleTate.quasiCharExponent_eq_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:05:27.841373+00:00
-- url     : https://prove2.me/theorems/caac567d-bf8d-50d2-8f3e-52b864bf0418
-- title:
--   Double Tate: quasi Char Exponent eq zero
-- statement:
--   The Double Tate construction uses the quasi Char Exponent eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerVanishingAtZero.lean#L9-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerVanishingAtZero.lean#L9-L12

import Mathlib
import Definitions.hex_11.hex_40.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_SquareIntegrable_SSmooth
import Definitions.hex_3c.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerVanishingAtZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.SchwartzSpaceL2
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DoubleTate

theorem GlobalTheory.CompanionTheory.DoubleTate.quasiCharExponent_eq_zero {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {χ : Fˣ →* ℂˣ} (h : ∀ x, ‖((χ x : ℂˣ) : ℂ)‖ = 1) :
    quasiCharExponent χ = 0 := by sorry
