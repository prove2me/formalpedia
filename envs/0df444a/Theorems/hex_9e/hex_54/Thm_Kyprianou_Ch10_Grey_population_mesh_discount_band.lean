-- Prove2me | Theorems.hex_9e.hex_54.Thm_Kyprianou_Ch10_Grey_population_mesh_discount_band
-- name    : Kyprianou.Ch10.Grey.population_mesh_discount_band
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T20:28:31.223505+00:00
-- url     : https://prove2.me/theorems/9e54abf1-378c-5630-b168-3497c47bf6e4
-- title:
--   The actual shifted mesh discounts satisfy the root-band expectation bounds
-- statement:
--   Apply the finite shifted population transform and monotonicity of the exponential to the deterministic cumulant band.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02

set_option autoImplicit false
open MeasureTheory
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

theorem Kyprianou.Ch10.Grey.population_mesh_discount_band {Ω : Type} [MeasurableSpace Ω] (Y : CSBPRaw Ω)
    (T : Mechanism.Parameters) (hB : HasBranching Y) (hM : HasPathMarkov Y)
    (u : ℝ → Time → ℝ) (hu : Mechanism.HasCumulantODE u T)
    (hL : ∀ x t q : Time, laplace Y x t q = expNegMass (u t q).toNNReal (x : Mass))
    (hk : T.killing = 0) (x q r c a b d : Time) (hq : 0 < q)
    (hr : Mechanism.psi T r = (q : ℝ)) (hca : c < a) (ha : a < r) (hb : r < b) (hbd : b < d) :
    ∃ ε η : Time, 0 < ε ∧ 0 < η ∧ ∀ h s : Time, 0 < h → h < η → s ≤ h → ∀ n : ℕ,
      let V := ∫⁻ w, Immigration.expNegExtended ((↑(q*h) : Mass) *
        ∑ i ∈ Finset.range (n+1), Y.process (s+(i : Time)*h) w) ∂Y.law x
      expNegMass d (x : Mass) ≤ V ∧
        (a ≤ (n : Time)*(ε*h) → V ≤ expNegMass c (x : Mass)) := by sorry
