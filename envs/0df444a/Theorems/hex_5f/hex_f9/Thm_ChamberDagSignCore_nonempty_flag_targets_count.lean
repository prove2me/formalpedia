-- Prove2me | Theorems.hex_5f.hex_f9.Thm_ChamberDagSignCore_nonempty_flag_targets_count
-- name    : ChamberDagSignCore.nonempty_flag_targets_count
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T22:50:38.634374+00:00
-- url     : https://prove2.me/theorems/5ff90f8f-f216-5242-82bb-02747148687d
-- title:
--   Nonempty flag targets count: Recurrence check: non-empty masks count maskCount r - 1 equals 2^r - 1
-- statement:
--   Recurrence check: non-empty masks count maskCount r - 1 equals 2^r - 1.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ChamberDagSignCore.nonempty_flag_targets_count` from `lean/ChamberDagSignCore.lean` (`ARR-2026-422KRPSP0Q96DTVT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Machine-Checked Sign-Vector Kernel and Exact-Rational Certificates for Flag Targets, Quasipolyhedral Non-Attainment, Frame Slices, and Acyclic Chamber DAGs", AIRR.SCIENCE record ARR-2026-422KRPSP0Q96DTVT, https://airr.science/papers/ARR-2026-422KRPSP0Q96DTVT/ (DOI: 10.5281/zenodo.24646515) â€” lean/ChamberDagSignCore.lean#L53-L65

import Definitions.hex_59.hex_a2.Def_ChamberDagSignCore_96DTVT

open ChamberDagSignCore

theorem ChamberDagSignCore.nonempty_flag_targets_count (r : Nat) :
    maskCount r = 2 ^ r ∧ (1 ≤ maskCount r ∧ maskCount r - 1 = 2 ^ r - 1) := by sorry
