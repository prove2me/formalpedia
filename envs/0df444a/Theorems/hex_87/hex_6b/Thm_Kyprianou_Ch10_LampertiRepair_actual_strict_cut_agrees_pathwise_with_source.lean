-- Prove2me | Theorems.hex_87.hex_6b.Thm_Kyprianou_Ch10_LampertiRepair_actual_strict_cut_agrees_pathwise_with_source
-- name    : Kyprianou.Ch10.LampertiRepair.actual_strict_cut_agrees_pathwise_with_source
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T15:20:16.738561+00:00
-- url     : https://prove2.me/theorems/876bad65-b806-5f0c-a0d9-1b85303a9bed
-- title:
--   Actual strict cutoff recovers the original reverse path
-- statement:
--   Detect the first bad encoded mark by right observations; before it the original raw reverse readout agrees and after it the strict path is killed.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.MeasurableSpace.Pi
import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

open MeasureTheory ProbabilityTheory Set Filter Function Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.actual_strict_cut_agrees_pathwise_with_source {Ω ξ η Γ : Type} [MeasurableSpace Ω] [MeasurableSpace ξ]
    [MeasurableSpace η] [MeasurableSpace Γ]
    (Y : CSBPRaw Ω) (x : Time) (hx : 0 < x)
    (hAbs : ∀ᵐ w ∂Y.law x, ∀ a b : Time, a ≤ b →
      Y.process a w = 0 → Y.process b w = 0)
    (X : Levy.PositiveJumpPaths ξ) (hX : Levy.HasLevyLaw X)
    (ζ : ξ → Mass) (hζ : Measurable ζ)
    (k : Time) (hK : Killing.HasExponentialKilling (X.law 0) ζ k)
    (D : Levy.PositiveJumpPaths η) (hD : Levy.HasLevyLaw D)
    (Q : Measure Γ) [IsProbabilityMeasure Q] (κ : Γ → Mass) (hκ : Measurable κ)
    (hReg : (¬ ∀ᵐ w ∂D.law (x : ℝ), Monotone (fun t => D.path t w)) →
      ∀ᵐ z ∂X.law 0, Levy.firstStrictNegative X.path z = 0)
    (V : Time → Ω → Mass) (L L₀ : Ω → Mass) (Z : Ω → Bool)
    (hV : Measurable (fun u : Time × Ω => V u.1 u.2))
    (hCl : ∀ w, L₀ w = if Z w then L w else ⊤)
    (hPre : ∀ w (t : Time), (t : Mass) < L w → V t w ≠ 0 ∧ V t w ≠ ⊤)
    (hPost : ∀ w (t : Time), L w ≤ (t : Mass) → V t w = if Z w then 0 else ⊤)
    (hVExact : ∀ᵐ w ∂Y.law x, ∀ t : Time,
      let a := Clock.inverse (Clock.occupation Y.process w) (t : Mass)
      V t w = if a = ⊤ then 0 else Y.process a.toNNReal w) :
    let W (p : Ω × ξ) (t : Time) :=
      if L₀ p.1 < (t : Mass) then
        let d := t - (L₀ p.1).toNNReal
        encodeKilled (Killing.atLifetime X.path ζ d p.2)
      else
        if V t p.1 = ⊤ then ((0,1) : ℝ × ℝ) else ((V t p.1).toReal,0)
    let G (p : η × Γ) (t : Time) := encodeKilled
      (Killing.atLifetime D.path (fun (_ : η) => κ p.2) t p.1)
    Measurable W →
    ((Y.law x).prod (X.law 0)).map W = ((D.law (x : ℝ)).prod Q).map G →
    ∀ᵐ p ∂(Y.law x).prod (X.law 0),
      let l := sInf {t : Mass | t ≠ ⊤ ∧ ((W p t.toNNReal).2 ≠ 0 ∨ (W p t.toNNReal).1 < 0)}
      l = L p.1 ∧
      (∀ (t : Time) (a : Mass), ((W p t).2 ≠ 0 ∨ (W p t).1 < 0) → (t : Mass) < a →
        ∃ q : ℚ, (Real.toNNReal (q : ℝ) : Mass) < a ∧
          ((W p (Real.toNNReal (q : ℝ))).2 ≠ 0 ∨ (W p (Real.toNNReal (q : ℝ))).1 < 0)) ∧
      ∀ t : Time, encodeKilled (lampertiReverse Y p.1 t) =
        if (t : Mass) < l then W p t else (0,1) := by
  sorry
