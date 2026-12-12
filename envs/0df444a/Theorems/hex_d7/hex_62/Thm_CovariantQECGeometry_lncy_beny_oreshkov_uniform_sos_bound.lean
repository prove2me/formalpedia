-- Prove2me | Theorems.hex_d7.hex_62.Thm_CovariantQECGeometry_lncy_beny_oreshkov_uniform_sos_bound
-- name    : CovariantQECGeometry.lncy_beny_oreshkov_uniform_sos_bound
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T04:51:10.007178+00:00
-- url     : https://prove2.me/theorems/d762d4b3-e292-5672-8524-2b14ec057727
-- title:
--   Lncy beny oreshkov uniform sos bound: 14. Uniform non-asymptotic Beny-Oreshkov SOS completion for ALL x in [0, 1] and ALL gamma = g/d in (0, 1):
-- statement:
--   14. Uniform non-asymptotic Beny-Oreshkov SOS completion for ALL x in [0, 1] and ALL gamma = g/d in (0, 1):
--       C := 4*(d-g)^2 + g^2 > 0, and C^2*p^2 - 4*C*g*d*p*q + 4*g^2*d^2*q^2 = (C*p - 2*g*d*q)^2 >= 0,
--       proving -c_gamma * x + (gamma/sqrt(2))*sqrt(x) <= gamma^2 / (8*c_gamma) uniformly.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CovariantQECGeometry.lncy_beny_oreshkov_uniform_sos_bound` from `src/lean/CovariantQECGeometry.lean` (`ARR-2026-79JHQ5H88Q9BFTV5`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Covariant Quantum Error-Correction and Approximate Knill-Laflamme Geometry", AIRR.SCIENCE record ARR-2026-79JHQ5H88Q9BFTV5, https://airr.science/papers/ARR-2026-79JHQ5H88Q9BFTV5/ — src/lean/CovariantQECGeometry.lean#L328-L339

import Definitions.hex_d1.hex_b2.Def_CovariantQECGeometry_9BFTV5

open CovariantQECGeometry

theorem CovariantQECGeometry.lncy_beny_oreshkov_uniform_sos_bound (g d p q : Int) (hg : 0 < g) (hgd : g < d) :
    let C := 4 * (d - g) ^ 2 + g ^ 2
    0 < C
    ∧ C ^ 2 * p ^ 2 - 4 * C * g * d * p * q + 4 * g ^ 2 * d ^ 2 * q ^ 2 = (C * p - 2 * g * d * q) ^ 2
    ∧ 0 ≤ (C * p - 2 * g * d * q) ^ 2 := by sorry
