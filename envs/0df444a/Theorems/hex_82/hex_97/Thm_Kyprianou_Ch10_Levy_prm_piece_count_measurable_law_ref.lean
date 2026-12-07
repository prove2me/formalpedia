-- Prove2me | Theorems.hex_82.hex_97.Thm_Kyprianou_Ch10_Levy_prm_piece_count_measurable_law_ref
-- name    : Kyprianou.Ch10.Levy.prm_piece_count_measurable_law_ref
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-07T10:43:17.960348+00:00
-- url     : https://prove2.me/theorems/82974ed3-c70f-5f86-a0d3-c8a399e40d14
-- title:
--   PRM piece counts are measurable with Poisson law at the reference intensity (O1 counts, corrected)
-- statement:
--   Let N be a KLS Poisson random measure with Levy measure nu on a probability space (Omega_0, P), with reference intensity (Lebesgue on [0, infinity)) x nu. For each piece k of the canonical partition of the intensity volume x nu, the piece count K k (omega) = (N(omega) of the k-th piece), as a natural number, is measurable, has Poisson law with mean the REFERENCE-intensity mass of the piece, and agrees almost everywhere with the PRM count. This corrects the sibling node prm_piece_count_measurable_law (afe60729), whose law clause used the full volume x nu mass: that clause is false, because the pieces partition all of R x R, so some piece carries negative-time mass that N never sees (obstruction O2'). The full-intensity law needs the negative-time Poisson top-up, which is a separate step; the count functions here are the true ones N produces.
-- source:
--   Ch10 Build 11 Phase 1 resumed, O1 (correction of afe60729; falsifier o1/falsify_o1_neg.py: piece [-1,1]x(0,inf), m-mass 2 vs ref-mass 1, empirical mean 0.986, chi2 vs Poisson(2) = 2701.9 p = 0; covering argument in o1/RUN_LOG.md section 1b).

import Definitions.hex_92.hex_28.Def_KLSModular_LevyStochCalc_Poisson_RandomMeasure
import Definitions.hex_68.hex_0e.Def_LeanLevy_RandomMeasure_PoissonPointFamily
import Mathlib

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false

namespace Kyprianou
namespace Ch10
namespace Levy

theorem _root_.Kyprianou.Ch10.Levy.prm_piece_count_measurable_law_ref
    {Ω₀ : Type} [MeasurableSpace Ω₀] {P : Measure Ω₀} [IsProbabilityMeasure P]
    {ν : Measure ℝ} [SigmaFinite ν]
    (N : LevyStochCalc.Poisson.PoissonRandomMeasure.{0, 0, 0} P ν) :
    ∃ K : ℕ → Ω₀ → ℕ,
      (∀ k, Measurable (K k)) ∧
      (∀ k, ProbabilityTheory.HasLaw (K k)
        (ProbabilityTheory.poissonMeasure
          ((LevyStochCalc.Poisson.referenceIntensity ν
            (ProbabilityTheory.prmPiece ((volume : Measure ℝ).prod ν) k)).toNNReal)) P) ∧
      (∀ k, ∀ᵐ ω ∂P, (K k ω : ℝ≥0∞) =
        N.N ω (ProbabilityTheory.prmPiece ((volume : Measure ℝ).prod ν) k)) := by sorry
