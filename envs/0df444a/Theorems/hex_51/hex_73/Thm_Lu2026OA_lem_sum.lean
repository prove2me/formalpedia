-- Prove2me | Theorems.hex_51.hex_73.Thm_Lu2026OA_lem_sum
-- name    : Lu2026OA.lem_sum
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T00:17:08.759382+00:00
-- url     : https://prove2.me/theorems/51730785-0a29-512d-88fb-d5aa198e7cad
-- title:
--   Lemma 3.7: the values +-(x0 + x1 + x2) modulo s
-- statement:
--   For s >= 5 coprime to 6, reducing x0 + x1 + x2 and its negative modulo s over P minus C gives exactly the nonzero elements of Z_s.
-- source:
--   X.-N. Lu, Orthogonal arrays OA(3,6,v) exist for all odd v >= 5, arXiv:2612.20554 (2026), Lemma 3.7

import Definitions.hex_75.hex_d3.Def_Lu2026OA_Defs
import Mathlib

namespace Lu2026OA

theorem lem_sum (s : ℕ) (hs : 5 ≤ s) (hcop : Nat.Coprime s 6) :
    ∀ y : ZMod s, y ≠ 0 ↔
      y ∈ (((Pset s).erase (Cquad s)).image
        (fun q => ZMod.castHom (dvd_mul_left s 3) (ZMod s) (q.1 + q.2.1 + q.2.2.1)) ∪
      ((Pset s).erase (Cquad s)).image
        (fun q => -ZMod.castHom (dvd_mul_left s 3) (ZMod s) (q.1 + q.2.1 + q.2.2.1))) := by
  sorry

end Lu2026OA
