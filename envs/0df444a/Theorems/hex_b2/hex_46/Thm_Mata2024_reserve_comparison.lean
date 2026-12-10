-- Prove2me | Theorems.hex_b2.hex_46.Thm_Mata2024_reserve_comparison
-- name    : Mata2024.reserve_comparison
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-04T13:15:33.877144+00:00
-- url     : https://prove2.me/theorems/b2465e6b-da79-57c8-8f5e-9b9a919cfa4c
-- title:
--   Support: coupling perturbed initial reserves
-- statement:
--   Increasing initial reserve within the barriers increases dividends and decreases injections by nondecreasing differences bounded by the perturbation. The reserve gap decreases in time and stays between zero and the initial perturbation.
-- source:
--   Mata López et al. (2024), arXiv:2306.12374v2, Equations (3.6)–(3.10).

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

namespace Mata2024

theorem reserve_comparison {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (M : Model P F) (b x ε : ℝ) (hb : 0 < b) (hx : 0 ≤ x) (he : 0 ≤ ε) (hxe : x+ε ≤ b) :
  let π := barrier M b x;
    let ρ := barrier M b (x+ε);
    ∀ᵐ ω ∂P,
      Monotone (fun t => ρ.L t ω-π.L t ω) ∧ Monotone (fun t => π.R t ω-ρ.R t ω) ∧
      Antitone (fun t => reserve M (x+ε) ρ t ω-reserve M x π t ω) ∧
      ∀ t, reserve M (x+ε) ρ t ω-reserve M x π t ω ∈ Icc 0 ε ∧
        ρ.L t ω-π.L t ω ∈ Icc 0 ε ∧ π.R t ω-ρ.R t ω ∈ Icc 0 ε := by
  sorry

end Mata2024
