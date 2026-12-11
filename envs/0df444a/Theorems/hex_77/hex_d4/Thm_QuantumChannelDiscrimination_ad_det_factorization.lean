-- Prove2me | Theorems.hex_77.hex_d4.Thm_QuantumChannelDiscrimination_ad_det_factorization
-- name    : QuantumChannelDiscrimination.ad_det_factorization
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T04:03:00.404765+00:00
-- url     : https://prove2.me/theorems/77d407bf-cd1f-59f4-976c-cca9d28bd718
-- title:
--   Ad det factorization: Exact homogenized determinant factorization for the 2x2 block M(p) of
-- statement:
--   Exact homogenized determinant factorization for the 2x2 block M(p) of
--       q*A_{g1} - (1-q)*A_{g2} (Theorem 2.1):
--       With q_phys = q/D, p_phys = p/P, a_i_phys = a_i/A:
--         m00*m11 - m01^2 = -p*(P-p)*q*(D-q)*(a1-a2)^2 <= 0 identically!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumChannelDiscrimination.ad_det_factorization` from `src/lean/QuantumChannelDiscrimination.lean` (`ARR-2026-7RJ8VSDGKK8VJRWE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Quantum Channel Discrimination Geometry: Arbitrary-Prior Amplitude-Damping Phase Transitions, Real-vs.-Complex-vs.-Entangled Covariant Hierarchies, Odd-Su", AIRR.SCIENCE record ARR-2026-7RJ8VSDGKK8VJRWE, https://airr.science/papers/ARR-2026-7RJ8VSDGKK8VJRWE/ — src/lean/QuantumChannelDiscrimination.lean#L23-L76

import Definitions.hex_23.hex_4e.Def_QuantumChannelDiscrimination_8VJRWE

open QuantumChannelDiscrimination

theorem QuantumChannelDiscrimination.ad_det_factorization (q D a1 a2 p P : Int) :
    ((2 * q - D) * (P - p)) * ((q * (a1 * a1) - (D - q) * (a2 * a2)) * p) -
      (q * a1 - (D - q) * a2) * (q * a1 - (D - q) * a2) * (p * (P - p)) =
    -(p * (P - p) * (q * (D - q) * ((a1 - a2) * (a1 - a2)))) := by sorry
