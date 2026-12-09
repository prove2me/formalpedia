-- Prove2me | Theorems.hex_8a.hex_d7.Thm_YangMillsClassGapCore_conj_inv
-- name    : YangMillsClassGapCore.conj_inv
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T20:30:17.727015+00:00
-- url     : https://prove2.me/theorems/8ad720a6-c0d0-57d7-98c6-9dabcb0d4bc0
-- title:
--   Conj inv: Conjugation commutes with inversion: `(u⁻¹ q u)⁻¹ = u⁻¹ q⁻¹ u`
-- statement:
--   Conjugation commutes with inversion: `(u⁻¹ q u)⁻¹ = u⁻¹ q⁻¹ u`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `YangMillsClassGapCore.conj_inv` from `lean/YangMillsClassGapCore.lean` (`ARR-2026-7D2BBEC8MJ8BM80S`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Cellulation-Independent Boundary Gauge Averaging and Sharp Class-Sector Gaps in Two-Dimensional Yang--Mills", AIRR.SCIENCE record ARR-2026-7D2BBEC8MJ8BM80S, https://airr.science/papers/ARR-2026-7D2BBEC8MJ8BM80S/ (DOI: 10.5281/zenodo.24652460) â€” lean/YangMillsClassGapCore.lean#L66-L70

import Definitions.hex_b1.hex_61.Def_YangMillsClassGapCore_8BM80S

open YangMillsClassGapCore

theorem YangMillsClassGapCore.conj_inv {G : Type} (grp : GroupOps G) (u q : G) :
    grp.inv (conj grp u q) = conj grp u (grp.inv q) := by sorry
