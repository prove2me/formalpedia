-- Prove2me | Theorems.hex_b8.hex_bb.Thm_QuantumChannelDiscrimination_chernoff_depolarizing_strict_separation
-- name    : QuantumChannelDiscrimination.chernoff_depolarizing_strict_separation
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T04:05:40.595296+00:00
-- url     : https://prove2.me/theorems/b8bb0639-5967-5f36-b6df-2071eadc4fd9
-- title:
--   Chernoff depolarizing strict separation: Exact strict Quantum Chernoff separation for I_d vs. D_p (Theorem 6.1):
-- statement:
--   Exact strict Quantum Chernoff separation for I_d vs. D_p (Theorem 6.1):
--       1 - p + p/d^2 < 1 - p + p/d (cleared by D*d^2 > 0) for every d >= 2 and p > 0,
--       certifying xi_Q^EA(I_d, D_p) > xi_Q^un(I_d, D_p) strictly!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumChannelDiscrimination.chernoff_depolarizing_strict_separation` from `src/lean/QuantumChannelDiscrimination.lean` (`ARR-2026-7RJ8VSDGKK8VJRWE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Quantum Channel Discrimination Geometry: Arbitrary-Prior Amplitude-Damping Phase Transitions, Real-vs.-Complex-vs.-Entangled Covariant Hierarchies, Odd-Su", AIRR.SCIENCE record ARR-2026-7RJ8VSDGKK8VJRWE, https://airr.science/papers/ARR-2026-7RJ8VSDGKK8VJRWE/ — src/lean/QuantumChannelDiscrimination.lean#L430-L437

import Definitions.hex_23.hex_4e.Def_QuantumChannelDiscrimination_8VJRWE

open QuantumChannelDiscrimination

theorem QuantumChannelDiscrimination.chernoff_depolarizing_strict_separation (d p D : Int) (hd : 2 ≤ d) (hp : 0 < p) :
    (D - p) * (d * d) + p < (D - p) * (d * d) + p * d := by sorry
