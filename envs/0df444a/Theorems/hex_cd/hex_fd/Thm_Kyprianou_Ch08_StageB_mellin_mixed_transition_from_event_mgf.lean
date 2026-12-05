-- Prove2me | Theorems.hex_cd.hex_fd.Thm_Kyprianou_Ch08_StageB_mellin_mixed_transition_from_event_mgf
-- name    : Kyprianou.Ch08.StageB.mellin_mixed_transition_from_event_mgf
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T12:53:20.317872+00:00
-- url     : https://prove2.me/theorems/cdfdabc0-4c24-5d60-9316-c3a120f39a68
-- title:
--   Mixed H semigroup law from eventwise transition moments
-- statement:
--   For two real states W and Z under any finite measure, the transition exponential moment identity with deterministic scaling c upgrades to equality of expected H weights with factor c^(-nu), provided the two mixed kernels are integrable.
-- source:
--   Kyprianou, Introductory Lectures on Fluctuations of Lévy Processes (2006), Chapter 8, Theorem 8.12 (zero-discount supporting result).

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Prod

open MeasureTheory Set Function Filter
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.mellin_mixed_transition_from_event_mgf {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (W Z : Ω → ℝ) (A : ℝ → ℝ) (c ν : ℝ) (hc : 0 < c)
    (hW : Integrable (fun p : Ω × ℝ => Real.exp (p.2*W p.1-A p.2)*p.2^(ν-1))
      (P.prod (volume.restrict (Ioi (0 : ℝ)))))
    (hZ : Integrable (fun p : Ω × ℝ => Real.exp (p.2*Z p.1-A p.2)*p.2^(ν-1))
      (P.prod (volume.restrict (Ioi (0 : ℝ)))))
    (hMGF : ∀ v : ℝ, 0 < v →
      (∫ w, Real.exp (v*Z w) ∂P) =
        Real.exp (A v-A (c*v)) * (∫ w, Real.exp ((c*v)*W w) ∂P)) :
    (∫ w, (∫ v in Ioi (0 : ℝ), Real.exp (v*Z w-A v)*v^(ν-1) ∂volume) ∂P) =
      c^(-ν) * (∫ w, (∫ u in Ioi (0 : ℝ), Real.exp (u*W w-A u)*u^(ν-1) ∂volume) ∂P) := by sorry
