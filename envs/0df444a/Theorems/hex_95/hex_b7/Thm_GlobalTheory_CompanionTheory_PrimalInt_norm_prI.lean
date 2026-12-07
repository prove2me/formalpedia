-- Prove2me | Theorems.hex_95.hex_b7.Thm_GlobalTheory_CompanionTheory_PrimalInt_norm_prI
-- name    : GlobalTheory.CompanionTheory.PrimalInt.norm_prI
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:15:02.77426+00:00
-- url     : https://prove2.me/theorems/95b7f8a5-9c18-54f9-9646-0716569916cc
-- title:
--   Primal Int: norm pr I
-- statement:
--   The Primal Int construction uses the norm pr I property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PrimitiveIntegralBoundOfParts.lean#L80-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PrimitiveIntegralBoundOfParts.lean#L80-L87

import Mathlib
import Definitions.hex_94.hex_ed.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealGammaLimits_ComplexMatrixMajorantIntegrable
import Definitions.hex_cd.hex_6f.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealSharpBounds_Bounds
import Definitions.hex_56.hex_80.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MeasurableRealWhittakerInverse
import Definitions.hex_d2.hex_ee.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MeasurableUnipotentFourierIntegral
import Definitions.hex_d8.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ValMeasurableEmbedding
import Definitions.hex_0e.hex_11.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PrimitiveIntegralBoundOfParts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open Ad3 Ad3.LR Ad3.LR.C Ad3.LR.B
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PrimalInt

theorem GlobalTheory.CompanionTheory.PrimalInt.norm_prI (k : ℕ) (Φ : Sw) (δ : Bool) (s : ℂ) (a : ℝˣ) (h : M22) :
    ‖prI k Φ δ s (a, h)‖ = ‖inn Φ 1 (Matrix.of h)‖ * |(Matrix.of h).det| ^ (-(1 : ℝ) / 2) *
      (‖Wm k (d2 a * (Matrix.of h)⁻¹)‖ * |(a : ℝ)| ^ (s.re - 1 / 2)) := by sorry
