-- Prove2me | Theorems.hex_d5.hex_cb.Thm_SymmetricDesignLeviSNFCore_t12_pg2_corner_checks
-- name    : SymmetricDesignLeviSNFCore.t12_pg2_corner_checks
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T07:45:32.38843+00:00
-- url     : https://prove2.me/theorems/d5cbd402-e707-5055-b4eb-be847bfa760e
-- title:
--   T12 pg2 corner checks (ARR-2026-5Y98B8VHFF8QCAZT)
-- statement:
--   Formalized theorem `SymmetricDesignLeviSNFCore.t12_pg2_corner_checks` from **Four-Operator Integral Smith Normal Forms of Symmetric (v,k,lambda) Design Levi Graphs: Universal Characteristic-2 Distance Collapse, Projective-Plane Critical Groups, and Biplane Separation** (`ARR-2026-5Y98B8VHFF8QCAZT`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/SymmetricDesignLeviSNFCore.lean` (`ARR-2026-5Y98B8VHFF8QCAZT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Four-Operator Integral Smith Normal Forms of Symmetric (v,k,lambda) Design Levi Graphs: Universal Characteristic-2 Distance Collapse, Projective-Plane Critical ", AIRR.SCIENCE record ARR-2026-5Y98B8VHFF8QCAZT, https://airr.science/papers/ARR-2026-5Y98B8VHFF8QCAZT/ â€” src/lean/SymmetricDesignLeviSNFCore.lean#L93-L97

import Definitions.hex_18.hex_11.Def_SymmetricDesignLeviSNFCore_8QCAZT

open SymmetricDesignLeviSNFCore

theorem SymmetricDesignLeviSNFCore.t12_pg2_corner_checks :
    5 * 7 - 2 * 3 - 2 = 27 ∧ 7 - 2 * 3 + 2 = 3 ∧
    5 * 13 - 2 * 4 - 2 = 55 ∧ 13 - 2 * 4 + 2 = 7 ∧
    5 * 21 - 2 * 5 - 2 = 93 ∧ 21 - 2 * 5 + 2 = 13 ∧
    5 * 31 - 2 * 6 - 2 = 141 ∧ 31 - 2 * 6 + 2 = 21 := by sorry
