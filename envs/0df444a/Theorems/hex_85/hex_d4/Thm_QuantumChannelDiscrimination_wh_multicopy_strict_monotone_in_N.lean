-- Prove2me | Theorems.hex_85.hex_d4.Thm_QuantumChannelDiscrimination_wh_multicopy_strict_monotone_in_N
-- name    : QuantumChannelDiscrimination.wh_multicopy_strict_monotone_in_N
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T04:04:34.819772+00:00
-- url     : https://prove2.me/theorems/85d49432-fb21-5afe-9362-35af2c01d146
-- title:
--   Wh multicopy strict monotone in N: Exact strict monotonicity of 2*(1 - ((d-1)/(d+1))^N) in N (Theorem 4.1):
-- statement:
--   Exact strict monotonicity of 2*(1 - ((d-1)/(d+1))^N) in N (Theorem 4.1):
--       ((d-1)/(d+1))^(N+1) < ((d-1)/(d+1))^N for every d >= 2 and N : Nat.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumChannelDiscrimination.wh_multicopy_strict_monotone_in_N` from `src/lean/QuantumChannelDiscrimination.lean` (`ARR-2026-7RJ8VSDGKK8VJRWE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Quantum Channel Discrimination Geometry: Arbitrary-Prior Amplitude-Damping Phase Transitions, Real-vs.-Complex-vs.-Entangled Covariant Hierarchies, Odd-Su", AIRR.SCIENCE record ARR-2026-7RJ8VSDGKK8VJRWE, https://airr.science/papers/ARR-2026-7RJ8VSDGKK8VJRWE/ — src/lean/QuantumChannelDiscrimination.lean#L308-L319

import Definitions.hex_23.hex_4e.Def_QuantumChannelDiscrimination_8VJRWE

open QuantumChannelDiscrimination

theorem QuantumChannelDiscrimination.wh_multicopy_strict_monotone_in_N (d N : Nat) (hd : 2 ≤ d) :
    (d - 1) ^ (N + 1) * (d + 1) ^ N < (d - 1) ^ N * (d + 1) ^ (N + 1) := by sorry
