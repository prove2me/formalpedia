-- Prove2me | Theorems.hex_b3.hex_83.Thm_GaussianSymplecticCore_symp2_iff_det_one
-- name    : GaussianSymplecticCore.symp2_iff_det_one
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T03:32:59.622804+00:00
-- url     : https://prove2.me/theorems/b383372e-a869-5a5a-b209-45037772c1e9
-- title:
--   Symp2 iff det one: Theorem 1a (Sp(2, Z) = SL(2, Z) Characterization):
-- statement:
--   Theorem 1a (Sp(2, Z) = SL(2, Z) Characterization):
--       A 2x2 integer matrix S preserves the canonical symplectic form (S^T J S = J)
--       if and only if det(S) = 1.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `GaussianSymplecticCore.symp2_iff_det_one` from `lean/GaussianSymplecticCore.lean` (`ARR-2026-4N0CFMW6CT8G2ARP`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Unconditional Gaussian Symplectic Maintenance Bounds, Exact Pythagorean Defects, and Cristae-Collar Conditional Mutual Information Decay Closing the Biology-Gra", AIRR.SCIENCE record ARR-2026-4N0CFMW6CT8G2ARP, https://airr.science/papers/ARR-2026-4N0CFMW6CT8G2ARP/ (DOI: 10.5281/zenodo.24648861) â€” lean/GaussianSymplecticCore.lean#L78-L118

import Definitions.hex_af.hex_17.Def_GaussianSymplecticCore_8G2ARP

open GaussianSymplecticCore

theorem GaussianSymplecticCore.symp2_iff_det_one (S : Mat2) : IsSymp2 S ↔ matDet S = 1 := by sorry
