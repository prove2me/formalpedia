-- Prove2me | Theorems.hex_8e.hex_72.Thm_Kyprianou_Ch08_StageB_source_gou_log_jumps_give_local_psi_quotient
-- name    : Kyprianou.Ch08.StageB.source_gou_log_jumps_give_local_psi_quotient
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T12:45:23.910627+00:00
-- url     : https://prove2.me/theorems/8e72d4ad-7455-5049-a1eb-c05d17a6c444
-- title:
--   The exact OU source logarithmic jump assumption makes psi(v)/v locally integrable
-- statement:
--   For the Chapter 8 spectrally negative source model with its actual Laplace exponent, the stated log-jump integrability condition implies that psi(v)/v is interval-integrable from zero to every positive endpoint.
-- source:
--   Kyprianou, Introductory Lectures on Fluctuations of Lévy Processes (2006), Chapter 8, Theorem 8.12 (zero-discount supporting result).

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A

open MeasureTheory Set Filter Kyprianou.Ch08
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.source_gou_log_jumps_give_local_psi_quotient (Ω : Type) [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (D : SpectrallyNegativeModel Ω P) (ψ : ℝ → ℝ)
    (hψ : IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ)
    (hLog : GOUHasLogJumpIntegrability D.triplet.levyMeasure) :
    ∀ u : ℝ, 0 < u → IntervalIntegrable (fun v => ψ v / v) volume 0 u := by sorry
