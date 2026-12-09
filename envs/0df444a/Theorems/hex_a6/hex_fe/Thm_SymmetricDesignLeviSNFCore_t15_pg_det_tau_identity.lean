-- Prove2me | Theorems.hex_a6.hex_fe.Thm_SymmetricDesignLeviSNFCore_t15_pg_det_tau_identity
-- name    : SymmetricDesignLeviSNFCore.t15_pg_det_tau_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T07:45:50.029754+00:00
-- url     : https://prove2.me/theorems/a6fe0578-e276-54fe-93a9-99763287ff68
-- title:
--   T15 pg det tau identity (ARR-2026-5Y98B8VHFF8QCAZT)
-- statement:
--   Formalized theorem `SymmetricDesignLeviSNFCore.t15_pg_det_tau_identity` from **Four-Operator Integral Smith Normal Forms of Symmetric (v,k,lambda) Design Levi Graphs: Universal Characteristic-2 Distance Collapse, Projective-Plane Critical Groups, and Biplane Separation** (`ARR-2026-5Y98B8VHFF8QCAZT`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/SymmetricDesignLeviSNFCore.lean` (`ARR-2026-5Y98B8VHFF8QCAZT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Four-Operator Integral Smith Normal Forms of Symmetric (v,k,lambda) Design Levi Graphs: Universal Characteristic-2 Distance Collapse, Projective-Plane Critical ", AIRR.SCIENCE record ARR-2026-5Y98B8VHFF8QCAZT, https://airr.science/papers/ARR-2026-5Y98B8VHFF8QCAZT/ â€” src/lean/SymmetricDesignLeviSNFCore.lean#L108-L111

import Definitions.hex_18.hex_11.Def_SymmetricDesignLeviSNFCore_8QCAZT

open SymmetricDesignLeviSNFCore

theorem SymmetricDesignLeviSNFCore.t15_pg_det_tau_identity (q : Nat) :
    pgOrder q = q * (q + 1) + 1 := by sorry
