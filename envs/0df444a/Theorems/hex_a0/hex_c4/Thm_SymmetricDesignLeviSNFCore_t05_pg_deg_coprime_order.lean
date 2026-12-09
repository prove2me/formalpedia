-- Prove2me | Theorems.hex_a0.hex_c4.Thm_SymmetricDesignLeviSNFCore_t05_pg_deg_coprime_order
-- name    : SymmetricDesignLeviSNFCore.t05_pg_deg_coprime_order
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T07:44:47.570411+00:00
-- url     : https://prove2.me/theorems/a0c4343e-3d52-5a2c-b47e-c0b0077eb03b
-- title:
--   T05 pg deg coprime order (ARR-2026-5Y98B8VHFF8QCAZT)
-- statement:
--   Formalized theorem `SymmetricDesignLeviSNFCore.t05_pg_deg_coprime_order` from **Four-Operator Integral Smith Normal Forms of Symmetric (v,k,lambda) Design Levi Graphs: Universal Characteristic-2 Distance Collapse, Projective-Plane Critical Groups, and Biplane Separation** (`ARR-2026-5Y98B8VHFF8QCAZT`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/SymmetricDesignLeviSNFCore.lean` (`ARR-2026-5Y98B8VHFF8QCAZT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Four-Operator Integral Smith Normal Forms of Symmetric (v,k,lambda) Design Levi Graphs: Universal Characteristic-2 Distance Collapse, Projective-Plane Critical ", AIRR.SCIENCE record ARR-2026-5Y98B8VHFF8QCAZT, https://airr.science/papers/ARR-2026-5Y98B8VHFF8QCAZT/ â€” src/lean/SymmetricDesignLeviSNFCore.lean#L52-L60

import Definitions.hex_18.hex_11.Def_SymmetricDesignLeviSNFCore_8QCAZT

open SymmetricDesignLeviSNFCore

theorem SymmetricDesignLeviSNFCore.t05_pg_deg_coprime_order (q d : Nat) (h1 : d ∣ pgDeg q) (h2 : d ∣ pgOrder q) :
    d ∣ 1 := by sorry
