-- Prove2me | Theorems.hex_cc.hex_90.Thm_YangMillsClassGapCore_lemma37_prefix_shift_conjugacy
-- name    : YangMillsClassGapCore.lemma37_prefix_shift_conjugacy
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T20:30:29.688781+00:00
-- url     : https://prove2.me/theorems/cc90022c-da60-5f13-bec1-937a8ccbe870
-- title:
--   Lemma37 prefix shift conjugacy: Exact algebraic heart of Lemma 3.7 (radial-cut prefix-shift conjugacy):
-- statement:
--   Exact algebraic heart of Lemma 3.7 (radial-cut prefix-shift conjugacy):
--   for arbitrary boundary holonomies `g, h`, arbitrary boundary prefix paths
--   `a1` (from `v1` to `w1`) and `b1` (from `v2` to `w2`), and shifted relative
--   transport `x = a1⁻¹ · y · b1`, the cut-disk exterior word equals the
--   `a1`-conjugate of `g · y · h⁻¹ · y⁻¹`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `YangMillsClassGapCore.lemma37_prefix_shift_conjugacy` from `lean/YangMillsClassGapCore.lean` (`ARR-2026-7D2BBEC8MJ8BM80S`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Cellulation-Independent Boundary Gauge Averaging and Sharp Class-Sector Gaps in Two-Dimensional Yang--Mills", AIRR.SCIENCE record ARR-2026-7D2BBEC8MJ8BM80S, https://airr.science/papers/ARR-2026-7D2BBEC8MJ8BM80S/ (DOI: 10.5281/zenodo.24652460) â€” lean/YangMillsClassGapCore.lean#L72-L96

import Definitions.hex_b1.hex_61.Def_YangMillsClassGapCore_8BM80S

open YangMillsClassGapCore

theorem YangMillsClassGapCore.lemma37_prefix_shift_conjugacy {G : Type} (grp : GroupOps G)
    (g h a1 b1 y : G) :
    annularWord grp (conj grp a1 g) (conj grp b1 h)
      (grp.mul (grp.mul (grp.inv a1) y) b1)
    = conj grp a1 (annularWord grp g h y) := by sorry
