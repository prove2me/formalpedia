-- Prove2me | Theorems.hex_6f.hex_d4.Thm_YmCoexistence_mul_le_mul_left_pure
-- name    : YmCoexistence.mul_le_mul_left_pure
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T19:22:02.665743+00:00
-- url     : https://prove2.me/theorems/6fd4fdf6-3fbc-586c-ad6e-c92b23d7eefa
-- title:
--   Mul le mul left pure (ARR-2026-0T8P9VVFY69KYSKD)
-- statement:
--   Formalized theorem `YmCoexistence.mul_le_mul_left_pure` from **Constructive Simultaneous Temporal Deconfinement and Spatial Confinement in (2+1)- and (3+1)-Dimensional Anisotropic SU(2) Lattice Yang-Mills Theory** (`ARR-2026-0T8P9VVFY69KYSKD`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/CoexistenceCerts.lean` (`ARR-2026-0T8P9VVFY69KYSKD`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Constructive Simultaneous Temporal Deconfinement and Spatial Confinement in (2+1)- and (3+1)-Dimensional Anisotropic SU(2) Lattice Yang-Mills Theory", AIRR.SCIENCE record ARR-2026-0T8P9VVFY69KYSKD, https://airr.science/papers/ARR-2026-0T8P9VVFY69KYSKD/ (DOI: 10.5281/zenodo.24651507) — src/lean/CoexistenceCerts.lean#L102-L105

import Definitions.hex_6d.hex_d7.Def_CoexistenceCerts_9KYSKD

open YmCoexistence

theorem YmCoexistence.mul_le_mul_left_pure (k : Nat) {a b : Nat} (h : a ≤ b) : k * a ≤ k * b := by sorry
