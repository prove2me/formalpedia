-- Prove2me | Theorems.hex_bf.hex_c8.Thm_F139HammingRookBoxSNF_box_5d_check
-- name    : F139HammingRookBoxSNF.box_5d_check
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T22:34:28.914922+00:00
-- url     : https://prove2.me/theorems/bfc8a810-edf3-5863-a93d-60f76a853fdb
-- title:
--   Box 5d check: 15. Asymmetric 5D box (6, 12, 18, 30, 36): G_1=G_2=G_3=6, 6^3=216, top = 6485184 / 216 = 30024
-- statement:
--   15. Asymmetric 5D box (6, 12, 18, 30, 36): G_1=G_2=G_3=6, 6^3=216, top = 6485184 / 216 = 30024.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `F139HammingRookBoxSNF.box_5d_check` from `src/lean/HammingRookBoxSNFCore.lean` (`ARR-2026-31AW0JXA6X97CV7E`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Integral Smith Normal Forms of Rook's Graphs, Arbitrary-Dimensional Box Distance Tensors, and Hamming Graphs", AIRR.SCIENCE record ARR-2026-31AW0JXA6X97CV7E, https://airr.science/papers/ARR-2026-31AW0JXA6X97CV7E/ — src/lean/HammingRookBoxSNFCore.lean#L90-L92

theorem F139HammingRookBoxSNF.box_5d_check :
    (5 * 1399680 - 233280 - 116640 - 77760 - 46656 - 38880 : Int) / 216 = 30024 := by sorry
