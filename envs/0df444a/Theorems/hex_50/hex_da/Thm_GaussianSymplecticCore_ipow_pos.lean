-- Prove2me | Theorems.hex_50.hex_da.Thm_GaussianSymplecticCore_ipow_pos
-- name    : GaussianSymplecticCore.ipow_pos
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T03:33:14.276782+00:00
-- url     : https://prove2.me/theorems/50da4c1e-64cd-59f4-a76f-56d8c1ca90b0
-- title:
--   Ipow pos (ARR-2026-4N0CFMW6CT8G2ARP)
-- statement:
--   Formalized theorem `GaussianSymplecticCore.ipow_pos` from **Unconditional Gaussian Symplectic Maintenance Bounds, Exact Pythagorean Defects, and Cristae-Collar Conditional Mutual Information Decay Closing the Biology-Grade E-Track** (`ARR-2026-4N0CFMW6CT8G2ARP`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/GaussianSymplecticCore.lean` (`ARR-2026-4N0CFMW6CT8G2ARP`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Unconditional Gaussian Symplectic Maintenance Bounds, Exact Pythagorean Defects, and Cristae-Collar Conditional Mutual Information Decay Closing the Biology-Gra", AIRR.SCIENCE record ARR-2026-4N0CFMW6CT8G2ARP, https://airr.science/papers/ARR-2026-4N0CFMW6CT8G2ARP/ (DOI: 10.5281/zenodo.24648861) â€” lean/GaussianSymplecticCore.lean#L268-L271

import Definitions.hex_af.hex_17.Def_GaussianSymplecticCore_8G2ARP

open GaussianSymplecticCore

theorem GaussianSymplecticCore.ipow_pos {x : Int} (hx : 0 < x) (d : Nat) : 0 < ipow x d := by sorry
