-- Prove2me | Theorems.hex_af.hex_e6.Thm_Kyprianou_Ch10_Levy_prm_piece_count_measurable_law
-- name    : Kyprianou.Ch10.Levy.prm_piece_count_measurable_law
-- status  : Open
-- author  : @pageman
-- created : 2026-12-07T10:38:25.899755+00:00
-- url     : https://prove2.me/theorems/afe60729-4601-5ae2-a6bf-911d4abb8579
-- title:
--   PRM piece counts are measurable with Poisson law (O1 counts)
-- statement:
--   Let N be a KLS Poisson random measure with Levy measure nu on a probability space (Omega_0, P). For each piece k of the canonical partition of the intensity volume x nu, the piece count K k (omega) = (N(omega) of the k-th piece), as a natural number, is measurable, has Poisson law with mean the intensity mass of the piece, and agrees almost everywhere with the PRM count. This is the count half of the O1 measurable enumeration of PRM atoms; it discharges the measurable_count and law_count fields of IsPoissonPointFamily for the extracted family in C0' (a4850f56).
-- source:
--   Ch10 Build 11 Phase 1 resumed, O1 (SCOPE.md section 3 C0; c0c1/RUN_LOG.md obstruction O1; falsify-first PASS in o1/falsify_o1.py).

import Definitions.hex_92.hex_28.Def_KLSModular_LevyStochCalc_Poisson_RandomMeasure
import Definitions.hex_68.hex_0e.Def_LeanLevy_RandomMeasure_PoissonPointFamily
import Mathlib

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false

namespace Kyprianou
namespace Ch10
namespace Levy

theorem _root_.Kyprianou.Ch10.Levy.prm_piece_count_measurable_law
    {Ω₀ : Type} [MeasurableSpace Ω₀] {P : Measure Ω₀} [IsProbabilityMeasure P]
    {ν : Measure ℝ} [SigmaFinite ν]
    (N : LevyStochCalc.Poisson.PoissonRandomMeasure.{0, 0, 0} P ν) :
    ∃ K : ℕ → Ω₀ → ℕ,
      (∀ k, Measurable (K k)) ∧
      (∀ k, ProbabilityTheory.HasLaw (K k)
        (ProbabilityTheory.poissonMeasure
          (((volume : Measure ℝ).prod ν) (ProbabilityTheory.prmPiece ((volume : Measure ℝ).prod ν) k)).toNNReal) P) ∧
      (∀ k, ∀ᵐ ω ∂P, (K k ω : ℝ≥0∞) =
        N.N ω (ProbabilityTheory.prmPiece ((volume : Measure ℝ).prod ν) k)) := by sorry
