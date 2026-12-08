-- Prove2me | Theorems.hex_4c.hex_a5.Thm_ValiantHierarchyCore_sumNat_le
-- name    : ValiantHierarchyCore.sumNat_le
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T16:52:17.269989+00:00
-- url     : https://prove2.me/theorems/4ca5c838-b02b-5412-acd5-7d5f0fd50c1b
-- title:
--   Sum Nat le (ARR-2026-0RD4KBMT418VAS9J)
-- statement:
--   Formalized theorem `ValiantHierarchyCore.sumNat_le` from **Constructive Graph State-Sum, Isoperimetric, and Dyadic-Placement Certificates for Separating Valiant's Algebraic Hierarchy** (`ARR-2026-0RD4KBMT418VAS9J`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/ValiantHierarchyCore.lean` (`ARR-2026-0RD4KBMT418VAS9J`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Constructive Graph State-Sum, Isoperimetric, and Dyadic-Placement Certificates for Separating Valiant's Algebraic Hierarchy", AIRR.SCIENCE record ARR-2026-0RD4KBMT418VAS9J, https://airr.science/papers/ARR-2026-0RD4KBMT418VAS9J/ (DOI: 10.5281/zenodo.24648121) â€” lean/ValiantHierarchyCore.lean#L103-L111

import Definitions.hex_cd.hex_ec.Def_ValiantHierarchyCore_8VAS9J

open ValiantHierarchyCore

theorem ValiantHierarchyCore.sumNat_le {n : Nat} (f g : Fin n → Nat) (h : ∀ i, f i ≤ g i) :
    sumNat f ≤ sumNat g := by sorry
