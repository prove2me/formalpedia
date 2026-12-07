-- Prove2me | Theorems.hex_91.hex_ca.Thm_Kyprianou_Ch10_LampertiRepair_original_strict_coupling_at_one_start
-- name    : Kyprianou.Ch10.LampertiRepair.original_strict_coupling_at_one_start
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T16:47:42.26067+00:00
-- url     : https://prove2.me/theorems/91ca2b22-6a60-5d8f-9327-0e1692ae9a26
-- title:
--   The strict stopped joint reconstruction uses the original population
-- statement:
--   Restore the raw path at the exact left seam with an independent continuation; its true strict cutoff agrees with the observed process.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.MeasurableSpace.Pi
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Independence.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas
open MeasureTheory ProbabilityTheory Set Filter Kyprianou.Ch10
open scoped NNReal ENNReal Topology
set_option autoImplicit false
set_option maxHeartbeats 650000

theorem Kyprianou.Ch10.LampertiRepair.original_strict_coupling_at_one_start {Ω D : Type} [MeasurableSpace Ω] [MeasurableSpace D]
    (R : Levy.PositiveJumpPaths D) (hR : Levy.HasLevyLaw R) (x : ℝ)
    (E : Measure Mass) [IsProbabilityMeasure E] (hPosE : ∀ᵐ c ∂E, c ≠ 0)
    (P : Measure Ω) [IsProbabilityMeasure P] (F : Ω → Time → ℝ × ℝ)
    (hF : Measurable F)
    (hLaw : P.map F = ((R.law x).prod E).map (fun p (t : Time) =>
      if (t : Mass) < p.2 then (R.path t p.1,(0 : ℝ)) else (0,1)))
    (bad cem : (Time → ℝ × ℝ) → Mass) (hb : Measurable bad) (hc : Measurable cem)
    (hRay : ∀ (p : Time → ℝ × ℝ) (c : Mass),
      (∀ t : Time, (p t).2 ≠ 0 ↔ c ≤ (t : Mass)) → cem p = c)
    (hBadRef : ∀ (p : D × Mass),
      bad (fun (t : Time) => if (t : Mass) < p.2 then (R.path t p.1,0) else (0,1)) =
        min (Levy.firstStrictNegative R.path p.1) p.2)
    (seam : (Time → ℝ × ℝ) → ℝ) (hm : Measurable seam)
    (hSeam : ∀ (f : Time → ℝ) (s : Time) (v : ℝ), 0 < s →
      Tendsto f (𝓝[<] s) (𝓝 v) →
      let p (t : Time) : ℝ × ℝ := if t < s then (f t,0) else (0,1)
      cem p = (s : Mass) → seam p = v)
    (hNoJump : ∀ a : Time, 0 < a → ∀ᵐ w ∂R.law x,
      Tendsto (fun t => R.path t w) (𝓝[<] a) (𝓝 (R.path a w)))
    (hPast : ∀ a : Time, IndepFun (fun w t => R.path (min t a) w)
      (fun w t => R.path (a+t) w - R.path a w) (R.law x))
    (hFuture : ∀ a : Time, (R.law x).map (fun w t => R.path (a+t) w - R.path a w) =
      (R.law 0).map (fun w t => R.path t w))
    (hJoint : Measurable (fun p : Time × D => R.path p.1 p.2))
    (u : Ω → Mass) (Z : Ω → Bool) (f g : Ω → Time → ℝ)
    (hGeom : ∀ᵐ w ∂P,
      bad (F w) = u w ∧
      (Z w = false → cem (F w) = u w) ∧ u w ≤ cem (F w) ∧
      (Z w = true → u w ≠ ⊤ → 0 < u w ∧ u w < cem (F w)) ∧ 0 < cem (F w) ∧
      ∀ t : Time, (t : Mass) < cem (F w) →
        (F w t).1 = if Z w = true ∧ u w ≤ (t : Mass) then g w (t-(u w).toNNReal) else f w t)
    (hLocal : ∀ᵐ w ∂P,
      (∀ t : Time, (t : Mass) < u w → ContinuousWithinAt (f w) (Ici t) t) ∧
      (∀ t, ContinuousWithinAt (g w) (Ici t) t) ∧ (g w 0 = 0) ∧
      ∃ (lf lg : Time → ℝ),
        (∀ t : Time, 0 < t → (t : Mass) < u w →
          Tendsto (f w) (𝓝[<] t) (𝓝 (lf t)) ∧ lf t ≤ f w t) ∧
        ∀ t : Time, 0 < t → Tendsto (g w) (𝓝[<] t) (𝓝 (lg t)) ∧ lg t ≤ g w t)
    (Y : Ω → Time → Option ℝ)
    (hSource : ∀ᵐ w ∂P,
      (∀ t : Time, F w t = if (t : Mass) < cem (F w) then ((F w t).1,0) else (0,1)) ∧
      bad (F w) =
        sInf {t : Mass | t ≠ ⊤ ∧ ((F w t.toNNReal).2 ≠ 0 ∨ (F w t.toNNReal).1 < 0)} ∧
      ∀ t : Time, encodeKilled (Y w t) =
        if (t : Mass) < bad (F w) then F w t else (0,1)) :
    let Q := P.prod (R.law 0)
    ∃ (X : Time → (Ω × D) → ℝ) (ζ : Ω × D → Mass),
      (∀ t, Measurable (X t)) ∧ Measurable ζ ∧
      Q.map (fun p => (ζ p,fun t => X t p)) = E.prod ((R.law x).map (fun w t => R.path t w)) ∧
      (∀ᵐ p ∂Q, (∀ t, ContinuousWithinAt (fun s => X s p) (Ici t) t) ∧
        ∀ t : Time, 0 < t → ∃ l : ℝ, Tendsto (fun s => X s p) (𝓝[<] t) (𝓝 l) ∧ l ≤ X t p) ∧
      ∀ᵐ p ∂Q, ∀ t : Time,
        Killing.atLifetime X (Killing.firstLifetime (Levy.firstStrictNegative X) ζ) t p = Y p.1 t := by
  sorry
