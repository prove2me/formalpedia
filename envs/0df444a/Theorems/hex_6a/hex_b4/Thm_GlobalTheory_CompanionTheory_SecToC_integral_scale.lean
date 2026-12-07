-- Prove2me | Theorems.hex_6a.hex_b4.Thm_GlobalTheory_CompanionTheory_SecToC_integral_scale
-- name    : GlobalTheory.CompanionTheory.SecToC.integral_scale
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:06:16.148987+00:00
-- url     : https://prove2.me/theorems/6ab4989e-4801-5c37-a2e4-3acc97d9ed12
-- title:
--   Sec To C: integral scale
-- statement:
--   The Sec To C construction uses the integral scale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SecondIntegralOfFubini.lean#L49-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SecondIntegralOfFubini.lean#L49-L78

import Mathlib
import Definitions.hex_00.hex_c1.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_SmoothMajorants_Bounds
import Definitions.hex_b0.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondIntegralOfFubini
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SecToC
open Ad3.K.LC Ad3.K.LC.B

theorem GlobalTheory.CompanionTheory.SecToC.integral_scale : ∀ (F : Ad3.K.LC.M22 × ℂ → ℝ) (c d e : ℂ), c ≠ 0 → d ≠ 0 → e ≠ 0 → Integrable F →
    Integrable (fun p : Ad3.K.LC.M22 × ℂ =>
      F (Matrix.of.symm (Matrix.of p.1 * Matrix.diagonal ![c, d]), e * p.2)) ∧
    ∫ p : Ad3.K.LC.M22 × ℂ, F (Matrix.of.symm (Matrix.of p.1 * Matrix.diagonal ![c, d]), e * p.2) =
      (‖c‖ ^ 4 * ‖d‖ ^ 4 * ‖e‖ ^ 2)⁻¹ * ∫ p, F p := by sorry
