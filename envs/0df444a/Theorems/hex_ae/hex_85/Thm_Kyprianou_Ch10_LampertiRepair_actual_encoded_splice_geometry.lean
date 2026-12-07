-- Prove2me | Theorems.hex_ae.hex_85.Thm_Kyprianou_Ch10_LampertiRepair_actual_encoded_splice_geometry
-- name    : Kyprianou.Ch10.LampertiRepair.actual_encoded_splice_geometry
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T10:01:05.316065+00:00
-- url     : https://prove2.me/theorems/ae85a438-d478-5a74-a0c5-1af682720a11
-- title:
--   The true independently spliced mass has a measurable encoding with absorbing cemetery
-- statement:
--   Use its actual terminal geometry and the killed copy. On each branch the encoded Laplace test is exactly the required spliced population or driver test.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

open MeasureTheory ProbabilityTheory Set Filter Function Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.actual_encoded_splice_geometry {Ω ξ : Type} [MeasurableSpace Ω] [MeasurableSpace ξ]
    (U : Time → Ω → Mass) (hU : Measurable (fun u : Time × Ω => U u.1 u.2))
    (X : Time → ξ → ℝ) (hX : Measurable (fun u : Time × ξ => X u.1 u.2))
    (ζ : ξ → Mass) (hζ : Measurable ζ)
    (L : Ω → Mass) (hL : Measurable L)
    (hUcem : ∀ w (a b : Time), a ≤ b → U a w = ⊤ → U b w = ⊤)
    (hZero : ∀ w (t : Time), L w ≠ ⊤ → U t w ≠ ⊤) :
    let V (t : Time) (p : Ω × ξ) :=
      if L p.1 < (t : Mass) then
        let d := t - (L p.1).toNNReal
        encodeKilled (Killing.atLifetime X ζ d p.2)
      else
        if U t p.1 = ⊤ then ((0,1) : ℝ × ℝ) else ((U t p.1).toReal,0)
    Measurable (fun u : Time × (Ω × ξ) => V u.1 u.2) ∧
    (∀ t p, (V t p).2 = 0 ∨ V t p = (0,1)) ∧
    (∀ a b : Time, a ≤ b → {p | (V b p).2 = 0} ⊆ {p | (V a p).2 = 0}) ∧
    (∀ q : Time, 0 < q → ∀ t p,
      (if (V t p).2 = 0 then Real.exp (-((q : ℝ) * (V t p).1)) else 0) =
        if L p.1 < (t : Mass) then
          let d := t - (L p.1).toNNReal
          if (d : Mass) < ζ p.2 then Real.exp (-((q : ℝ) * X d p.2)) else 0
        else
          (expNegMass q (U t p.1)).toReal) := by sorry
