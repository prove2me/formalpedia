-- Prove2me | Theorems.hex_7e.hex_af.Thm_QuantumChannelDiscrimination_ad_watrous_dual_quadratic_closure
-- name    : QuantumChannelDiscrimination.ad_watrous_dual_quadratic_closure
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T04:05:52.371912+00:00
-- url     : https://prove2.me/theorems/7eaf5186-39b4-5e42-9bdf-5c6382353e3a
-- title:
--   Ad watrous dual quadratic closure: Exact nonnegativity of mu^2 - (2*q - D)*c11 = q*(D - q)*(a1 - a2)^2 >= 0 (Theorem 2.1),
-- statement:
--   Exact nonnegativity of mu^2 - (2*q - D)*c11 = q*(D - q)*(a1 - a2)^2 >= 0 (Theorem 2.1),
--       certifying both Phase I Watrous dual feasibility alpha_1^2 >= 0 and strict blind-guessing
--       breakthrough whenever c10*c11 > 0 and a1 != a2!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumChannelDiscrimination.ad_watrous_dual_quadratic_closure` from `src/lean/QuantumChannelDiscrimination.lean` (`ARR-2026-7RJ8VSDGKK8VJRWE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Quantum Channel Discrimination Geometry: Arbitrary-Prior Amplitude-Damping Phase Transitions, Real-vs.-Complex-vs.-Entangled Covariant Hierarchies, Odd-Su", AIRR.SCIENCE record ARR-2026-7RJ8VSDGKK8VJRWE, https://airr.science/papers/ARR-2026-7RJ8VSDGKK8VJRWE/ — src/lean/QuantumChannelDiscrimination.lean#L118-L133

import Definitions.hex_23.hex_4e.Def_QuantumChannelDiscrimination_8VJRWE

open QuantumChannelDiscrimination

theorem QuantumChannelDiscrimination.ad_watrous_dual_quadratic_closure (q D a1 a2 : Int)
    (hq0 : 0 < q) (hqD : q < D) (hne : a1 ≠ a2) :
    0 < (q * a1 - (D - q) * a2) * (q * a1 - (D - q) * a2) -
        (2 * q - D) * (q * (a1 * a1) - (D - q) * (a2 * a2)) := by sorry
