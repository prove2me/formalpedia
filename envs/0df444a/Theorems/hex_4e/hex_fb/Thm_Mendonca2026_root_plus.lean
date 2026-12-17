-- Prove2me | Theorems.hex_4e.hex_fb.Thm_Mendonca2026_root_plus
-- name    : Mendonca2026.root_plus
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T07:16:37.586538+00:00
-- url     : https://prove2.me/theorems/4efb6f02-4d12-5043-8040-412334b3ad0b
-- title:
--   A class with positive defect below q^N has a plus root
-- statement:
--   For q >= 2, 1 <= j < q^N, if a class of depth N + 1 with root colour op has defect j, then op is plus (a min root gives value at most q^N).
-- source:
--   J. R. G. Mendonça, Euler zigzag numbers in symmetry-reduced min-plus evaluation trees, arXiv:2612.25142 (2026), Proof of Lemma 1 and Lemma 2 (root analysis)

import Definitions.hex_81.hex_21.Def_Mendonca2026_Defs
import Mathlib

namespace Mendonca2026

theorem root_plus (q N j : ℕ) (hq : 2 ≤ q) (hj : 1 ≤ j) (hjN : j < q ^ N) (op : Op)
    (s : Sym (Cls q N) q) (h : val q (N + 1) (op, s) + (q - 1) * j = q ^ (N + 1)) :
    op = Op.plus := by
  sorry

end Mendonca2026
