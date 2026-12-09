-- Prove2me | Theorems.hex_9d.hex_32.Thm_YangMillsClassGapCore_group_inv_mul
-- name    : YangMillsClassGapCore.group_inv_mul
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T20:29:29.143967+00:00
-- url     : https://prove2.me/theorems/9d325587-fc27-5081-a4fa-aa0ade9b54da
-- title:
--   Group inv mul: Anti-homomorphism law for inversion: `(a · b)⁻¹ = b⁻¹ · a⁻¹`
-- statement:
--   Anti-homomorphism law for inversion: `(a · b)⁻¹ = b⁻¹ · a⁻¹`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `YangMillsClassGapCore.group_inv_mul` from `lean/YangMillsClassGapCore.lean` (`ARR-2026-7D2BBEC8MJ8BM80S`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Cellulation-Independent Boundary Gauge Averaging and Sharp Class-Sector Gaps in Two-Dimensional Yang--Mills", AIRR.SCIENCE record ARR-2026-7D2BBEC8MJ8BM80S, https://airr.science/papers/ARR-2026-7D2BBEC8MJ8BM80S/ (DOI: 10.5281/zenodo.24652460) â€” lean/YangMillsClassGapCore.lean#L52-L58

import Definitions.hex_b1.hex_61.Def_YangMillsClassGapCore_8BM80S

open YangMillsClassGapCore

theorem YangMillsClassGapCore.group_inv_mul {G : Type} (grp : GroupOps G) (a b : G) :
    grp.inv (grp.mul a b) = grp.mul (grp.inv b) (grp.inv a) := by sorry
