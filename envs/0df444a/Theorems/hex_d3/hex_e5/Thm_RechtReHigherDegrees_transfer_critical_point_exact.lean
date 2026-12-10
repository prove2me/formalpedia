-- Prove2me | Theorems.hex_d3.hex_e5.Thm_RechtReHigherDegrees_transfer_critical_point_exact
-- name    : RechtReHigherDegrees.transfer_critical_point_exact
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T03:27:21.838404+00:00
-- url     : https://prove2.me/theorems/d3e5e16b-2aea-562c-a1b9-af68af871a77
-- title:
--   Transfer critical point exact: Theorem 13: Exact critical-point identities at lam_crit = (3n - 2)/n:
-- statement:
--   Theorem 13: Exact critical-point identities at lam_crit = (3n - 2)/n:
--       det(T) = 1 and Tr(T)/2 = 1 - 1/n identically for all n.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `RechtReHigherDegrees.transfer_critical_point_exact` from `lean/RechtReHigherDegrees.lean` (`ARR-2026-361KBXV4HJ99VSD5`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Phase Transitions n_*(6) = 8 and n_*(7) = 11, Exact Word-Wise 2x2 Transfer-Matrix Law, and Constructive Upper-Bound Refutations (m >= 20) for the Recht-Re", AIRR.SCIENCE record ARR-2026-361KBXV4HJ99VSD5, https://airr.science/papers/ARR-2026-361KBXV4HJ99VSD5/ — lean/RechtReHigherDegrees.lean#L183-L211

import Definitions.hex_76.hex_93.Def_RechtReHigherDegrees_99VSD5

open RechtReHigherDegrees RechtReHigherDegrees.Mat2

theorem RechtReHigherDegrees.transfer_critical_point_exact (n : Int) :
    (n - 1) * (n * (n + 2) - 2 * (3 * n - 2)) + (n - 2) * ((3 * n - 2) - n) = n * (n - 1) * (n - 2) ∧
    (n * (n - 2) + (n * (n + 2) - 2 * (3 * n - 2))) = 2 * (n - 1) * (n - 2) := by sorry
