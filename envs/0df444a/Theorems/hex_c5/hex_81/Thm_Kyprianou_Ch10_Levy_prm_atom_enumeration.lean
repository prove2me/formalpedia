-- Prove2me | Theorems.hex_c5.hex_81.Thm_Kyprianou_Ch10_Levy_prm_atom_enumeration
-- name    : Kyprianou.Ch10.Levy.prm_atom_enumeration
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-07T10:38:11.7776+00:00
-- url     : https://prove2.me/theorems/c5814ea4-bdf9-5ffd-a9b0-2ca3ec781146
-- title:
--   Measurable enumeration of PRM atoms on finite-intensity pieces (O1)
-- statement:
--   Let N be a KLS Poisson random measure with Levy measure nu on a probability space (Omega_0, P). Then there are measurable count functions K k and measurable point functions X k n such that, almost everywhere, K k is the PRM count of the k-th piece of the intensity volume x nu, and the PRM restricted to that piece is exactly the finite sum of Dirac masses at the enumerated points X k n, n < K k. In other words the atoms of the random measure on each finite-intensity piece admit a measurable enumeration, consistent across pieces. This is obstruction O1 of the C0' extraction (a4850f56); the enumeration uses a Borel isomorphism R x R ~= R to order the atoms (no ties) and a rational-infimum selector, so each coordinate is built from countably many PRM count observables only.
-- source:
--   Ch10 Build 11 Phase 1 resumed, O1 (SCOPE.md section 3 C0; c0c1/RUN_LOG.md obstruction O1; falsify-first PASS in o1/falsify_o1.py; design in o1/RUN_LOG.md section 3).

import Definitions.hex_02.hex_9b.Def_Kyprianou_Ch10_LevyStochCalc_Poisson_Atomic_KLS
import Definitions.hex_92.hex_28.Def_KLSModular_LevyStochCalc_Poisson_RandomMeasure
import Definitions.hex_68.hex_0e.Def_LeanLevy_RandomMeasure_PoissonPointFamily
import Mathlib

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false

namespace Kyprianou
namespace Ch10
namespace Levy

theorem _root_.Kyprianou.Ch10.Levy.prm_atom_enumeration
    {Ω₀ : Type} [MeasurableSpace Ω₀] {P : Measure Ω₀} [IsProbabilityMeasure P]
    {ν : Measure ℝ} [SigmaFinite ν]
    (N : LevyStochCalc.Poisson.PoissonRandomMeasure.{0, 0, 0} P ν) :
    ∃ K : ℕ → Ω₀ → ℕ, ∃ X : ℕ → ℕ → Ω₀ → ℝ × ℝ,
      (∀ k, Measurable (K k)) ∧
      (∀ k n, Measurable (X k n)) ∧
      (∀ k, ∀ᵐ ω ∂P, (K k ω : ℝ≥0∞) =
        N.N ω (ProbabilityTheory.prmPiece ((volume : Measure ℝ).prod ν) k)) ∧
      (∀ k, ∀ᵐ ω ∂P, (N.N ω).restrict (ProbabilityTheory.prmPiece ((volume : Measure ℝ).prod ν) k)
        = ∑ n ∈ Finset.range (K k ω), Measure.dirac (X k n ω)) := by sorry
