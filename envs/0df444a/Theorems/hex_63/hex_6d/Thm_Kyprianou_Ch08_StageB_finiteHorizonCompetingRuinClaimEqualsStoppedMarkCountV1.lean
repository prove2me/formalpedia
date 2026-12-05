-- Prove2me | Theorems.hex_63.hex_6d.Thm_Kyprianou_Ch08_StageB_finiteHorizonCompetingRuinClaimEqualsStoppedMarkCountV1
-- name    : Kyprianou.Ch08.StageB.finiteHorizonCompetingRuinClaimEqualsStoppedMarkCountV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:52:12.83568+00:00
-- url     : https://prove2.me/theorems/636da582-a38c-56f5-bb38-fa8a51326916
-- title:
--   Finite Horizon Competing Ruin Claim Equals Stopped Mark Count
-- statement:
--   The stated exact supporting identity for competing spectrally negative Lévy components.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_95.hex_bf.Def_Kyprianou_Ch08_StageCFoundation_C
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Theorems.hex_a8.hex_4b.Thm_Kyprianou_Ch08_StageB_competingReserveLeftLimitAndUniqueJumpV1
import Theorems.hex_44.hex_d3.Thm_Kyprianou_Ch08_StageB_componentClaimPrePost_iff_stoppedStrictMarkV1
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Independence.Basic
import Mathlib.Topology.Order.LeftRightLim
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Filter Set Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB AvramDividend.Classical
open scoped NNReal ENNReal BigOperators Classical Topology
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.finiteHorizonCompetingRuinClaimEqualsStoppedMarkCountV1 {Ω : Type} (n : ℕ) (C : CompetingRiskPathData Ω n) (i : Fin n)
    (x : ℝ) (A : Set (ℝ × ℝ)) (hA : MeasurableSet A) (w : Ω) (H : ℝ≥0)
    (hCad : ∀ j : Fin n, ProbabilityTheory.IsCadlag (fun t => C.component j t w)) :
    let Y := shifted C.total x
    let τ := tauMinus Y 0 w
    let L := fun t => Function.leftLim (fun u => Y u w) t
    let Z := fun t => C.component i t w - Function.leftLim (fun u => C.component i u w) t
    Measurable L → Measurable Z →
    (∀ (t : ℝ≥0), 0 < t → Z t ≠ 0 → ∀ j : Fin n, j ≠ i →
      C.component j t w - Function.leftLim (fun u => C.component j u w) t = 0) →
    (∀ (t : ℝ≥0), 0 < t → (t : WithTop ℝ≥0) ≤ τ → Z t ≠ 0 → L t + Z t ≠ 0) →
    let N := (Measure.count.restrict {t : ℝ≥0 | 0 < t ∧ Z t ≠ 0}).map (fun t => (t,Z t))
    N {p : ℝ≥0 × ℝ | p.1 ≤ H ∧ (p.1 : WithTop ℝ≥0) ≤ τ ∧
      L p.1 + p.2 < 0 ∧ (L p.1,L p.1 + p.2) ∈ A} =
      if ComponentClaimPrePost n C i x A w ∧ τ ≤ (H : WithTop ℝ≥0) then 1 else 0 := by sorry
