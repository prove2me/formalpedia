-- Prove2me | Theorems.hex_7a.hex_63.Thm_HKOT23_measuredBatchLaw_circuit_seed
-- name    : HKOT23.measuredBatchLaw_circuit_seed
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-05T21:26:48.192317+00:00
-- url     : https://prove2.me/theorems/7a6364b2-d634-5034-b8bd-158b7ccb554f
-- title:
--   Exact equality of the HKOT measured batch law and the finite circuit transcript law
-- statement:
--   Suppose a full uniform binary seed splits bijectively into one seed block per copy, and every basis circuit implements the Born law specified by its corresponding block. The independent HKOT measured batch law then evaluates every measurable event as the exact sum over full binary seeds and circuit outcomes. This is the interface needed for transferring the rounded estimator’s guarantee to a single coherent circuit.
-- source:
--   Haah, Kothari, O’Donnell and Tang, arXiv:2302.14066v2, Appendix C, exact finite-seed implementation of the measured basis/outcome law.

import Mathlib
import Definitions.hex_64.hex_93.Def_HKOT23_PureTomography
import Definitions.hex_83.hex_a7.Def_HKOT23Verified_Def_HKOT23_MeasuredEnsembles
import Theorems.hex_3f.hex_30.Thm_HKOT23_measuredBatchLaw_finite_seed

set_option autoImplicit false
open QAlgorithms Matrix MeasureTheory HKOT23
open scoped ENNReal

open Classical in
theorem HKOT23.measuredBatchLaw_circuit_seed
    {b m h : ℕ} (P : PureTomography b m)
    (seed : Qubits P.seedBits ≃ (Fin m → Qubits h))
    (V : Qubits h → Matrix.unitaryGroup (Fin (2^b)) ℂ)
    (μ : Measure (Matrix.unitaryGroup (Fin (2^b)) ℂ)) [IsProbabilityMeasure μ]
    (hμ : μ = (Fintype.card (Qubits h):ℝ≥0∞)⁻¹ • ∑ r : Qubits h, Measure.dirac (V r))
    (u : EuclideanSpace ℂ (Qubits b)) (hu : ‖u‖=1) :
    let F := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (bitsEquivFin b)
    let X := Fin m → Matrix.unitaryGroup (Fin (2^b)) ℂ × Fin (2^b)
    ∀ (E : Set X), MeasurableSet E →
      Measurable (fun z => ENNReal.ofReal (singleBornWeight (F u) z)) →
      (∀ r j x, singleBornWeight (F u) (V (seed r j),bitsEquivFin b x) =
        Complex.normSq (((P.basisCircuit r j).unitary *ᵥ u.ofLp) x)) →
      (measuredBatchLaw m μ (F u)).real E =
        (Fintype.card (Qubits P.seedBits):ℝ)⁻¹ *
          ∑ r : Qubits P.seedBits, ∑ x : Fin m → Qubits b,
            if (fun j => (V (seed r j),bitsEquivFin b (x j))) ∈ E
            then ∏ j, Complex.normSq (((P.basisCircuit r j).unitary *ᵥ u.ofLp) (x j)) else 0 := by sorry
