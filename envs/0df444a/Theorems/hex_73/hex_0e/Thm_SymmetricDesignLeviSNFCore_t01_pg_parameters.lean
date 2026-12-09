-- Prove2me | Theorems.hex_73.hex_0e.Thm_SymmetricDesignLeviSNFCore_t01_pg_parameters
-- name    : SymmetricDesignLeviSNFCore.t01_pg_parameters
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T07:44:03.119137+00:00
-- url     : https://prove2.me/theorems/730e9e9d-6ac8-5103-b59b-4d5158c6353c
-- title:
--   T01 pg parameters (ARR-2026-5Y98B8VHFF8QCAZT)
-- statement:
--   Formalized theorem `SymmetricDesignLeviSNFCore.t01_pg_parameters` from **Four-Operator Integral Smith Normal Forms of Symmetric (v,k,lambda) Design Levi Graphs: Universal Characteristic-2 Distance Collapse, Projective-Plane Critical Groups, and Biplane Separation** (`ARR-2026-5Y98B8VHFF8QCAZT`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/SymmetricDesignLeviSNFCore.lean` (`ARR-2026-5Y98B8VHFF8QCAZT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Four-Operator Integral Smith Normal Forms of Symmetric (v,k,lambda) Design Levi Graphs: Universal Characteristic-2 Distance Collapse, Projective-Plane Critical ", AIRR.SCIENCE record ARR-2026-5Y98B8VHFF8QCAZT, https://airr.science/papers/ARR-2026-5Y98B8VHFF8QCAZT/ â€” src/lean/SymmetricDesignLeviSNFCore.lean#L10-L15

import Definitions.hex_18.hex_11.Def_SymmetricDesignLeviSNFCore_8QCAZT

open SymmetricDesignLeviSNFCore

theorem SymmetricDesignLeviSNFCore.t01_pg_parameters :
    pgOrder 2 = 7 ∧ pgDeg 2 = 3 ∧
    pgOrder 3 = 13 ∧ pgDeg 3 = 4 ∧
    pgOrder 4 = 21 ∧ pgDeg 4 = 5 ∧
    pgOrder 5 = 31 ∧ pgDeg 5 = 6 ∧
    pgOrder 7 = 57 ∧ pgDeg 7 = 8 := by sorry
