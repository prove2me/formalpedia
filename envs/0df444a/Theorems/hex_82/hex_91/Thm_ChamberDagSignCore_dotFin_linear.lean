-- Prove2me | Theorems.hex_82.hex_91.Thm_ChamberDagSignCore_dotFin_linear
-- name    : ChamberDagSignCore.dotFin_linear
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T22:50:58.374363+00:00
-- url     : https://prove2.me/theorems/82915fde-3cb9-5ff2-a363-a81727bc4308
-- title:
--   Dot Fin linear (ARR-2026-422KRPSP0Q96DTVT)
-- statement:
--   Formalized theorem `ChamberDagSignCore.dotFin_linear` from **Machine-Checked Sign-Vector Kernel and Exact-Rational Certificates for Flag Targets, Quasipolyhedral Non-Attainment, Frame Slices, and Acyclic Chamber DAGs** (`ARR-2026-422KRPSP0Q96DTVT`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/ChamberDagSignCore.lean` (`ARR-2026-422KRPSP0Q96DTVT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Machine-Checked Sign-Vector Kernel and Exact-Rational Certificates for Flag Targets, Quasipolyhedral Non-Attainment, Frame Slices, and Acyclic Chamber DAGs", AIRR.SCIENCE record ARR-2026-422KRPSP0Q96DTVT, https://airr.science/papers/ARR-2026-422KRPSP0Q96DTVT/ (DOI: 10.5281/zenodo.24646515) â€” lean/ChamberDagSignCore.lean#L108-L126

import Definitions.hex_59.hex_a2.Def_ChamberDagSignCore_96DTVT

open ChamberDagSignCore

theorem ChamberDagSignCore.dotFin_linear {d : Nat} (a x y : Fin d → Int) (l1 l2 : Int) :
    dotFin a (fun i => l1 * x i + l2 * y i) = l1 * dotFin a x + l2 * dotFin a y := by sorry
