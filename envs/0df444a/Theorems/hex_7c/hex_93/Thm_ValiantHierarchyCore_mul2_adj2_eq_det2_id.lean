-- Prove2me | Theorems.hex_7c.hex_93.Thm_ValiantHierarchyCore_mul2_adj2_eq_det2_id
-- name    : ValiantHierarchyCore.mul2_adj2_eq_det2_id
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T16:52:06.384688+00:00
-- url     : https://prove2.me/theorems/7c93c697-3cd5-5e10-9aee-d5bfde6df493
-- title:
--   Mul2 adj2 eq det2 id: Theorem 2 (Universal 2x2 Adjugate-Cofactor Identity):
-- statement:
--   Theorem 2 (Universal 2x2 Adjugate-Cofactor Identity):
--       For EVERY integer 2x2 matrix M: M * adj2(M) = det2(M) * I_2.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ValiantHierarchyCore.mul2_adj2_eq_det2_id` from `lean/ValiantHierarchyCore.lean` (`ARR-2026-0RD4KBMT418VAS9J`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Constructive Graph State-Sum, Isoperimetric, and Dyadic-Placement Certificates for Separating Valiant's Algebraic Hierarchy", AIRR.SCIENCE record ARR-2026-0RD4KBMT418VAS9J, https://airr.science/papers/ARR-2026-0RD4KBMT418VAS9J/ (DOI: 10.5281/zenodo.24648121) â€” lean/ValiantHierarchyCore.lean#L85-L95

import Definitions.hex_cd.hex_ec.Def_ValiantHierarchyCore_8VAS9J

open ValiantHierarchyCore

theorem ValiantHierarchyCore.mul2_adj2_eq_det2_id (M : Mat2) :
    mul2 M (adj2 M) = ⟨det2 M, 0, 0, det2 M⟩ := by sorry
