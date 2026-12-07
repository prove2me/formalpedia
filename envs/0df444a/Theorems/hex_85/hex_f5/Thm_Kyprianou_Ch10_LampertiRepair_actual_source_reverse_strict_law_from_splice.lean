-- Prove2me | Theorems.hex_85.hex_f5.Thm_Kyprianou_Ch10_LampertiRepair_actual_source_reverse_strict_law_from_splice
-- name    : Kyprianou.Ch10.LampertiRepair.actual_source_reverse_strict_law_from_splice
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T15:26:54.687312+00:00
-- url     : https://prove2.me/theorems/85f5d005-44cd-506e-916e-644eeecaebdb
-- title:
--   The original reverse occupation path has the actual strictly stopped driver law
-- statement:
--   Use the chronological strict cut on the common encoded splice law, and justify the original absorbing zero readout directly.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.MeasurableSpace.Pi
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.MeasureTheory.Measure.Prod
section
open MeasureTheory Set Kyprianou.Ch10
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.actual_source_reverse_strict_law_from_splice {Ω ξ η Γ : Type} [MeasurableSpace Ω] [MeasurableSpace ξ]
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
    (Y.law x).map (fun w t => encodeKilled (lampertiReverse Y w t)) =
      ((D.law (x : ℝ)).prod Q).map (fun p t => encodeKilled (Killing.atLifetime D.path
        (fun w => min (Levy.firstStrictNegative D.path w) (κ p.2)) t p.1)) := by
  sorry
