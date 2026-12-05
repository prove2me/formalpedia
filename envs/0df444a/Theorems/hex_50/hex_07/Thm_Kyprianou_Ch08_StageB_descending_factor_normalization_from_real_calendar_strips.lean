-- Prove2me | Theorems.hex_50.hex_07.Thm_Kyprianou_Ch08_StageB_descending_factor_normalization_from_real_calendar_strips
-- name    : Kyprianou.Ch08.StageB.descending_factor_normalization_from_real_calendar_strips
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T11:48:47.147777+00:00
-- url     : https://prove2.me/theorems/50074775-904e-515b-8820-4ed1086954bb
-- title:
--   Zero-calendar-rate descending factor from positive-rate real-strip identities
-- statement:
--   Let ψ and the positive-calendar-rate height factors be real analytic on the positive axis. Suppose the real-strip cross-multiplied Wiener–Hopf identity holds at each positive calendar rate, with right-continuity in calendar rate at zero. Whenever the zero-rate exponent and ψ are positive above Φ(0), the zero-rate exponent is a positive constant times ψ(β)/(β−Φ(0)) there. This does not divide by the limiting killing term.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.Monotone
import Mathlib.Tactic

set_option autoImplicit false
open Filter Set Topology

/-- A positive-rate Wiener--Hopf identity known in a real strip determines
the zero-calendar-rate factor. The two height parameters are compared
before the calendar rate vanishes, so no limiting killing rate is divided out. -/

theorem Kyprianou.Ch08.StageB.descending_factor_normalization_from_real_calendar_strips (ψ Φ : ℝ → ℝ) (K : ℝ → ℝ → ℝ)
    (hψ : AnalyticOnNhd ℝ ψ (Ioi 0))
    (hK : ∀ p : ℝ, 0 < p → AnalyticOnNhd ℝ (K p) (Ioi 0))
    (hΦ0 : 0 ≤ Φ 0) (hΦ : Tendsto Φ (𝓝[>] (0 : ℝ)) (𝓝 (Φ 0)))
    (hK0 : ∀ β : ℝ, 0 < β →
      Tendsto (fun p => K p β) (𝓝[>] (0 : ℝ)) (𝓝 (K 0 β)))
    (hStrip : ∀ p : ℝ, 0 < p →
      ∃ b : ℝ, 0 < b ∧ ∀ β ∈ Ioo 0 b,
        p * (β - Φ p) * K p β = Φ p * (ψ β - p) * K p 0)
    (hψpos : ∀ β : ℝ, Φ 0 < β → 0 < ψ β)
    (hKpos : ∀ β : ℝ, Φ 0 < β → 0 < K 0 β) :
    ∃ c : ℝ, 0 < c ∧ ∀ β : ℝ, Φ 0 < β →
      K 0 β = c * (ψ β / (β - Φ 0)) := by sorry
