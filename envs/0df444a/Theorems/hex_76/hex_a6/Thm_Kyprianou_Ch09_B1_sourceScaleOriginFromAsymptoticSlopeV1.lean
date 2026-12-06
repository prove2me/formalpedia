-- Prove2me | Theorems.hex_76.hex_a6.Thm_Kyprianou_Ch09_B1_sourceScaleOriginFromAsymptoticSlopeV1
-- name    : Kyprianou.Ch09.B1.sourceScaleOriginFromAsymptoticSlopeV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T19:13:18.317654+00:00
-- url     : https://prove2.me/theorems/76a6bc91-6243-5d9c-9bca-1ffd726639c8
-- title:
--   Source scale origin from its BV asymptotic slope
-- statement:
--   If the nondecreasing Chapter 9 scale function W has its given Laplace transform and ψ(θ)/θ tends to d>0, then W(0)=1/d.
-- source:
--   Kyprianou (2006), Chapter 9, supporting lemma.

import Definitions.hex_7a.hex_3f.Def_Kyprianou_Ch09_SourceCore
import Theorems.hex_eb.hex_4c.Thm_Kyprianou_Ch08_StageB_laplaceScaleAbelianOriginV1
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.FieldSimp
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped Topology
open Kyprianou.Ch09.B1

/-- The BV drift is recovered from W(0) by the scaled Laplace transform.
This uses the Chapter 9 scale predicate directly and does not require
identifying the source jump measure with another triplet representation. -/

theorem Kyprianou.Ch09.B1.sourceScaleOriginFromAsymptoticSlopeV1 (ψ : ℝ → ℝ) (q d : ℝ) (W : ℝ → ℝ)
    (hd : 0 < d) (hScale : IsScale ψ q W)
    (hMon : MonotoneOn W (Ici 0))
    (hSlope : Tendsto (fun θ => ψ θ / θ) atTop (𝓝 d)) :
    W 0 = 1 / d := by sorry
