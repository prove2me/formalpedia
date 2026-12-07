-- Prove2me | Theorems.hex_bd.hex_e8.Thm_Kyprianou_Ch10_Grey_actual_cumulant_positive_finite_mass_all_times
-- name    : Kyprianou.Ch10.Grey.actual_cumulant_positive_finite_mass_all_times
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T22:07:40.167098+00:00
-- url     : https://prove2.me/theorems/bde82878-4274-56cd-a2a5-e9daa7542f92
-- title:
--   The actual population law charges strictly positive finite mass at every finite time
-- statement:
--   Near time zero the two unit-mass Laplace parameters are distinguished. This forces positive finite mass and hence strict monotonicity in every parameter. Compose on an equal subdivision to obtain strict monotonicity at arbitrary finite time.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Analysis.SpecialFunctions.Exp

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
set_option autoImplicit false

theorem Kyprianou.Ch10.Grey.actual_cumulant_positive_finite_mass_all_times
    {Ω : Type*} [MeasurableSpace Ω] (Y : CSBPRaw Ω)
    (u : Time → Time → Time) (hu : HasCumulant Y u)
    (hS : ∀ s t θ, u (s + t) θ = u s (u t θ))
    (h0 : ∀ θ, u 0 θ = θ)
    (hLim : ∀ θ, 0 < θ → Tendsto (fun s => u s θ) (𝓝 0) (𝓝 θ))
    (t : Time) :
    0 < Y.law 1 {w | Y.process t w ∈ Ioo 0 ⊤} := by sorry
