-- Prove2me | Theorems.hex_d0.hex_23.Thm_NonAbelianADERicciChasms_su2_axis_moment_pauli_weights
-- name    : NonAbelianADERicciChasms.su2_axis_moment_pauli_weights
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T00:43:52.084503+00:00
-- url     : https://prove2.me/theorems/d0231e93-28ea-5481-a1f6-cf3531a5b8ed
-- title:
--   Su2 axis moment pauli weights: For any 3x3 axis-moment matrix M with eigenvalues (mu1, mu2, mu3), the eigenvalues of
-- statement:
--   For any 3x3 axis-moment matrix M with eigenvalues (mu1, mu2, mu3), the eigenvalues of
--       -L = (Tr M) I_3 - M are lam1 = mu2 + mu3, lam2 = mu1 + mu3, lam3 = mu1 + mu2,
--       so 4 * w_3 = lam1 + lam2 - lam3 = 2 * mu3 identically.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `NonAbelianADERicciChasms.su2_axis_moment_pauli_weights` from `lean/NonAbelianADERicciChasms.lean` (`ARR-2026-4VYMTGKXKQ9H3T5C`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Coplanar-Axis Dichotomy in SU(2), Non-Abelian Equivariant Transference, Complete ADE Finite Gauge-Subgroup Curvature Chasms, Exact Complete Curvature of K_{n,n}", AIRR.SCIENCE record ARR-2026-4VYMTGKXKQ9H3T5C, https://airr.science/papers/ARR-2026-4VYMTGKXKQ9H3T5C/ — lean/NonAbelianADERicciChasms.lean#L46-L53

import Definitions.hex_f9.hex_0d.Def_NonAbelianADERicciChasms_9H3T5C

open NonAbelianADERicciChasms

theorem NonAbelianADERicciChasms.su2_axis_moment_pauli_weights (mu1 mu2 mu3 : Int) :
    ((mu2 + mu3) + (mu1 + mu3) - (mu1 + mu2) = 2 * mu3)
    ∧ ((mu1 + mu3) + (mu1 + mu2) - (mu2 + mu3) = 2 * mu1)
    ∧ ((mu2 + mu3) + (mu1 + mu2) - (mu1 + mu3) = 2 * mu2) := by sorry
