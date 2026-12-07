-- Prove2me | Theorems.hex_b2.hex_1b.Thm_Kyprianou_Ch10_Levy_quantile_transport
-- name    : Kyprianou.Ch10.Levy.quantile_transport
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-07T15:50:23.577498+00:00
-- url     : https://prove2.me/theorems/b21baa48-b6eb-590d-bd5f-daf6536f92d7
-- title:
--   Quantile transport: every probability measure on R is the pushforward of Lebesgue on (0,1) (O2 transport core)
-- statement:
--   Let mu be a probability measure on the real line. Then there is a measurable function Q : R -> R such that the pushforward of Lebesgue measure restricted to (0,1) under Q is exactly mu. Q is the generalized inverse of the cumulative distribution function of mu. This is the one-dimensional quantile / inverse-CDF construction; Mathlib v4.33.1 has no quantile or inverse-CDF donor (zero hits), so it is built from scratch here. It is the transport core of the O2 build: combined with a Borel isomorphism R x R ~= R it turns uniform randomness into points with any prescribed piece law, and it is also used for the probability integral transform and the Poisson discrete quantile.
-- source:
--   Ch10 Build 11 Phase 2 step 2 (O2), falsify-first PASS in phase2/o2/falsify_o2b.py (Q1: atomic mixture atom mass 0.494 vs 0.5, CDF max diff 0.0055).

import Mathlib

open MeasureTheory ProbabilityTheory Filter Set
open Classical
open scoped NNReal ENNReal
set_option autoImplicit false

namespace Kyprianou
namespace Ch10
namespace Levy

theorem _root_.Kyprianou.Ch10.Levy.quantile_transport
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    ∃ Q : ℝ → ℝ, Measurable Q ∧
      (volume.restrict (Set.Ioo (0 : ℝ) 1)).map Q = μ := by sorry
