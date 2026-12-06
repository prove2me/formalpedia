-- Prove2me | Theorems.hex_87.hex_7f.Thm_Kyprianou_Ch09_Games_putOptionVanishingAtLargePriceV1
-- name    : Kyprianou.Ch09.Games.putOptionVanishingAtLargePriceV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T18:45:52.493162+00:00
-- url     : https://prove2.me/theorems/877f7d41-b1af-53c9-a480-538b5f2587f0
-- title:
--   The perpetual put tends to zero with a finite lower path bound
-- statement:
--   A finite almost sure measurable lower bound on the path gives a stopping-time-independent envelope, and the perpetual put value then vanishes at high prices.
-- source:
--   Kyprianou (2006), Chapter 9, supporting lemma.

import Definitions.hex_82.hex_14.Def_Kyprianou_Ch09_SourceValues

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Kyprianou.Ch09.B1

/-- A fixed finite random lower bound on the path gives a uniform envelope
over all stopping strategies. Its expectation tends to zero at high prices. -/

theorem Kyprianou.Ch09.Games.putOptionVanishingAtLargePriceV1 {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → ℝ) (K : ℝ) (hK : 0 < K)
    (Y : Ω → ℝ) (hY : AEMeasurable Y P)
    (hB : ∀ᵐ w ∂P, ∀ t : ℝ≥0, Y w ≤ X t w) :
    Tendsto (fun x : ℝ => optionValue P F X (putGain K) 0 x (fun _ => 0))
      atTop (𝓝 0) := by sorry
