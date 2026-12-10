-- Prove2me | Theorems.hex_c7.hex_e2.Thm_YmCoexistence_denominator_sqrt_bound
-- name    : YmCoexistence.denominator_sqrt_bound
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T19:23:01.681998+00:00
-- url     : https://prove2.me/theorems/c7e21573-7079-559a-9aa3-c515bff25563
-- title:
--   Denominator sqrt bound: Theorem 1 (Analytic Lemma 4.2(a)): Rational form of sqrt(2 - t) >= sqrt(2) * (1 - t/2)
-- statement:
--   Theorem 1 (Analytic Lemma 4.2(a)): Rational form of sqrt(2 - t) >= sqrt(2) * (1 - t/2)
--       on t in [0, 1], i.e. 2d * (2d - t) >= (2d - t)^2 for all 0 <= t <= d.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `YmCoexistence.denominator_sqrt_bound` from `src/lean/CoexistenceCerts.lean` (`ARR-2026-0T8P9VVFY69KYSKD`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Constructive Simultaneous Temporal Deconfinement and Spatial Confinement in (2+1)- and (3+1)-Dimensional Anisotropic SU(2) Lattice Yang-Mills Theory", AIRR.SCIENCE record ARR-2026-0T8P9VVFY69KYSKD, https://airr.science/papers/ARR-2026-0T8P9VVFY69KYSKD/ (DOI: 10.5281/zenodo.24651507) — src/lean/CoexistenceCerts.lean#L111-L117

import Definitions.hex_6d.hex_d7.Def_CoexistenceCerts_9KYSKD

open YmCoexistence

theorem YmCoexistence.denominator_sqrt_bound (d t : Nat) (h : t ≤ 2 * d) :
    (2 * d - t) * (2 * d - t) ≤ (2 * d) * (2 * d - t) := by sorry
