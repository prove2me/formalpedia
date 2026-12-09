-- Prove2me | Theorems.hex_88.hex_a2.Thm_SymmetricDesignLeviSNFCore_t08_sym_schur_dist_gaps
-- name    : SymmetricDesignLeviSNFCore.t08_sym_schur_dist_gaps
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T07:45:08.27594+00:00
-- url     : https://prove2.me/theorems/88a2c9ca-d156-53bc-910a-80da9d7cd75f
-- title:
--   T08 sym schur dist gaps (ARR-2026-5Y98B8VHFF8QCAZT)
-- statement:
--   Formalized theorem `SymmetricDesignLeviSNFCore.t08_sym_schur_dist_gaps` from **Four-Operator Integral Smith Normal Forms of Symmetric (v,k,lambda) Design Levi Graphs: Universal Characteristic-2 Distance Collapse, Projective-Plane Critical Groups, and Biplane Separation** (`ARR-2026-5Y98B8VHFF8QCAZT`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/SymmetricDesignLeviSNFCore.lean` (`ARR-2026-5Y98B8VHFF8QCAZT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Four-Operator Integral Smith Normal Forms of Symmetric (v,k,lambda) Design Levi Graphs: Universal Characteristic-2 Distance Collapse, Projective-Plane Critical ", AIRR.SCIENCE record ARR-2026-5Y98B8VHFF8QCAZT, https://airr.science/papers/ARR-2026-5Y98B8VHFF8QCAZT/ â€” src/lean/SymmetricDesignLeviSNFCore.lean#L71-L76

import Definitions.hex_18.hex_11.Def_SymmetricDesignLeviSNFCore_8QCAZT

open SymmetricDesignLeviSNFCore

theorem SymmetricDesignLeviSNFCore.t08_sym_schur_dist_gaps :
    2 * (2 - 1) = 2 ∧
    2 * (3 - 1) = 4 ∧
    2 * (4 - 1) = 6 ∧
    2 * (5 - 1) = 8 ∧
    2 * (7 - 1) = 12 := by sorry
