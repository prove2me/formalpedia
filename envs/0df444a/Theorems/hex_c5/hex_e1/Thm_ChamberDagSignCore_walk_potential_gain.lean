-- Prove2me | Theorems.hex_c5.hex_e1.Thm_ChamberDagSignCore_walk_potential_gain
-- name    : ChamberDagSignCore.walk_potential_gain
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T22:50:27.19019+00:00
-- url     : https://prove2.me/theorems/c5e1f03e-46f6-5500-ba12-ceae50e47c63
-- title:
--   Walk potential gain: Helper: along any directed walk of length k under a strict integer potential Phi,
-- statement:
--   Helper: along any directed walk of length k under a strict integer potential Phi,
--       Phi(v) >= Phi(u) + k.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ChamberDagSignCore.walk_potential_gain` from `lean/ChamberDagSignCore.lean` (`ARR-2026-422KRPSP0Q96DTVT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Machine-Checked Sign-Vector Kernel and Exact-Rational Certificates for Flag Targets, Quasipolyhedral Non-Attainment, Frame Slices, and Acyclic Chamber DAGs", AIRR.SCIENCE record ARR-2026-422KRPSP0Q96DTVT, https://airr.science/papers/ARR-2026-422KRPSP0Q96DTVT/ (DOI: 10.5281/zenodo.24646515) â€” lean/ChamberDagSignCore.lean#L16-L33

import Definitions.hex_59.hex_a2.Def_ChamberDagSignCore_96DTVT

open ChamberDagSignCore

theorem ChamberDagSignCore.walk_potential_gain {V : Type} (E : V → V → Prop) (Phi : V → Int)
    (hmono : ∀ u v : V, E u v → Phi u < Phi v) :
    ∀ (k : Nat) (u v : V), DirWalk E k u v → Phi u + (k : Int) ≤ Phi v := by sorry
