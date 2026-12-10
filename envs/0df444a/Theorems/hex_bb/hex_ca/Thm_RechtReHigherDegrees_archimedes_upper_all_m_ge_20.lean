-- Prove2me | Theorems.hex_bb.hex_ca.Thm_RechtReHigherDegrees_archimedes_upper_all_m_ge_20
-- name    : RechtReHigherDegrees.archimedes_upper_all_m_ge_20
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T03:27:45.990188+00:00
-- url     : https://prove2.me/theorems/bbca4d00-c5c0-5a72-99de-26b23f1aa3a7
-- title:
--   Archimedes upper all m ge 20: Theorem 17: Universal Archimedes upper-refutation threshold:
-- statement:
--   Theorem 17: Universal Archimedes upper-refutation threshold:
--       pi < 22/7 implies m*(1 - cos(2*pi/m)) <= 2*pi^2/m < 968/(49m) < 1 for EVERY m >= 20 (EXACT SHARP INTEGER!).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `RechtReHigherDegrees.archimedes_upper_all_m_ge_20` from `lean/RechtReHigherDegrees.lean` (`ARR-2026-361KBXV4HJ99VSD5`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Phase Transitions n_*(6) = 8 and n_*(7) = 11, Exact Word-Wise 2x2 Transfer-Matrix Law, and Constructive Upper-Bound Refutations (m >= 20) for the Recht-Re", AIRR.SCIENCE record ARR-2026-361KBXV4HJ99VSD5, https://airr.science/papers/ARR-2026-361KBXV4HJ99VSD5/ — lean/RechtReHigherDegrees.lean#L240-L243

import Definitions.hex_76.hex_93.Def_RechtReHigherDegrees_99VSD5

open RechtReHigherDegrees RechtReHigherDegrees.Mat2

theorem RechtReHigherDegrees.archimedes_upper_all_m_ge_20 (m : Int) (hm : m ≥ 20) :
    2 * (22 : Int) * 22 < 7 * 7 * m := by sorry
