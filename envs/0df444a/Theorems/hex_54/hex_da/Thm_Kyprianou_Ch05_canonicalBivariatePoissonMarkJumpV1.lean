-- Prove2me | Theorems.hex_54.hex_da.Thm_Kyprianou_Ch05_canonicalBivariatePoissonMarkJumpV1
-- name    : Kyprianou.Ch05.canonicalBivariatePoissonMarkJumpV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T09:51:48.719787+00:00
-- url     : https://prove2.me/theorems/54da2e5e-60d3-4d7f-95a2-303f0bba8a8d
-- title:
--   canonicalBivariatePoissonMarkJumpV1
-- statement:
--   For the nonnegative marked Poisson pair, all positive-time active marks give the actual two-coordinate jumps, and each positive second-coordinate jump has an active point. Combine weighted fibre evaluation, distinct arrival times and null-set exclusion.
-- source:
--   Kyprianou (2006), Chapter 5, Exercise 5.4.

import Definitions.hex_81.hex_35.Def_LeanLevy_RandomMeasure_PoissonFiltration
import Theorems.hex_46.hex_a6.Thm_Kyprianou_Ch05_bivariateTruncatedProjectionIntegrableV1
import Theorems.hex_5d.hex_78.Thm_Kyprianou_Ch05_canonicalPositivePoissonJumpFibreV1WeightedV1
import Theorems.hex_69.hex_e6.Thm_Kyprianou_Ch05_positivePoissonDistinctActiveTimesV1GenericV1
open MeasureTheory ProbabilityTheory Filter Set Complex Topology Kyprianou.Ch05
open scoped NNReal ENNReal Classical
set_option autoImplicit false

theorem Kyprianou.Ch05.canonicalBivariatePoissonMarkJumpV1
    {Λ : Type} [MeasurableSpace Λ] (Q : Measure Λ) [IsProbabilityMeasure Q]
    (Pi : Measure (ℝ × ℝ)) [SigmaFinite Pi]
    (K : ℕ → Λ → ℕ) (Z : ℕ → ℕ → Λ → ℝ × (ℝ × ℝ))
    (hd : IsPoissonPointFamily K Z ((volume : Measure ℝ).prod Pi) Q)
    (hs : Pi ((Ici (0 : ℝ)) ×ˢ (Ici (0 : ℝ)))ᶜ = 0)
    (hi : (∫⁻ z, ENNReal.ofReal (min (1 : ℝ) (z.1+z.2)) ∂Pi) < ⊤)
    (d e : ℝ) (hd0 : 0 ≤ d) (he0 : 0 ≤ e) :
    let C := fun (q : ℝ × ℝ → ℝ) (c : ℝ) (t : NNReal) (w : Λ) =>
      c*(t : ℝ) + (∫⁻ z in Ioc (0 : ℝ) (t : ℝ) ×ˢ {y | 0 < q y},
        ENNReal.ofReal (q z.2) ∂(poissonRandomMeasure K Z w)).toReal
    ∀ᵐ w ∂Q,
      (∀ i : ℕ × ℕ, i.2 < K i.1 w → 0 < (Z i.1 i.2 w).1 →
        let t := (Z i.1 i.2 w).1.toNNReal
        C Prod.fst d t w - Function.leftLim (fun s => C Prod.fst d s w) t = (Z i.1 i.2 w).2.1 ∧
        C Prod.snd e t w - Function.leftLim (fun s => C Prod.snd e s w) t = (Z i.1 i.2 w).2.2) ∧
      (∀ t : NNReal, 0 < t → 0 < C Prod.snd e t w - Function.leftLim (fun s => C Prod.snd e s w) t →
        ∃ i : ℕ × ℕ, i.2 < K i.1 w ∧ (Z i.1 i.2 w).1 = (t : ℝ)) := by sorry
