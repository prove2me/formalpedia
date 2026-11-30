-- Prove2me | Theorems.hex_aa.hex_4d.Thm_GlobalTheory_CompanionTheory_InvGammaStrip_exists_norm_inv_Gamma_le
-- name    : GlobalTheory.CompanionTheory.InvGammaStrip.exists_norm_inv_Gamma_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T00:50:57.48593+00:00
-- url     : https://prove2.me/theorems/aa4d7ba3-50b1-5f11-8f00-4e45a90957d0
-- title:
--   Inv Gamma Strip: exists norm inv Gamma le
-- statement:
--   The Inv Gamma Strip construction uses the exists norm inv Gamma le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormInvGammaLeReflect.lean#L99-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormInvGammaLeReflect.lean#L99-L117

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

theorem GlobalTheory.CompanionTheory.InvGammaStrip.exists_norm_inv_Gamma_le (a b : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, a ≤ z.re → z.re ≤ b →
      ‖(Complex.Gamma z)⁻¹‖ ≤ C * Real.exp (π * |z.im|) := by sorry
