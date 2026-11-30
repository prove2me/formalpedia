-- Prove2me | Theorems.hex_6a.hex_ac.Thm_GlobalTheory_CompanionTheory_InvGammaStrip_exists_bound_far
-- name    : GlobalTheory.CompanionTheory.InvGammaStrip.exists_bound_far
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T11:24:45.956165+00:00
-- url     : https://prove2.me/theorems/6aac885c-4c8d-4784-91b2-c5c8cc6850a9
-- title:
--   Inv Gamma Strip: exists bound far
-- statement:
--   The Inv Gamma Strip construction uses the exists bound far property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormInvGammaLeReflect.lean#L54-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormInvGammaLeReflect.lean#L54-L97

import Mathlib
import Definitions.hex_b0.hex_61.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ExplicitFormula_LGrowthGamma
import Definitions.hex_f1.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_DigammaBoundVerticalStrip
import Definitions.hex_c2.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormInvGammaLeReflect
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex Set
open scoped Real
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.InvGammaStrip

theorem GlobalTheory.CompanionTheory.InvGammaStrip.exists_bound_far (a b : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z : ℂ, a ≤ z.re → z.re ≤ b → 1 ≤ |z.im| →
      ‖(Complex.Gamma z)⁻¹‖ ≤ K * Real.exp (π * |z.im|) := by sorry
