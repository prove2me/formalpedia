-- Prove2me | Theorems.hex_5b.hex_4b.Thm_CirclePackingConstants_thirty_six_sixth_cell_alternative
-- name    : CirclePackingConstants.thirty_six_sixth_cell_alternative
-- status  : Proved
-- author  : @Gonçalo Perdigão
-- created : 2026-11-29T02:33:58.47044+00:00
-- url     : https://prove2.me/theorems/5b4b6f65-96e5-5ec0-af48-d68065bbdf39
-- title:
--   A cell matching or two opposite-corner points in the 36-point mesh
-- statement:
--   Consider 36 labelled integer points in $[0,7680]^2$. For every two distinct labels, write $u$ and $v$ for the differences in their horizontal and vertical coordinates, and assume the outward-rounded separation condition
--
--   $$1536^2 < (|u|+1)^2+(|v|+1)^2.$$
--
--   Divide each side into six intervals of length $1280$ and take the resulting 36 closed square cells. At least one of the following holds.
--
--   1. The cells can be matched bijectively to the labels, with every matched point lying in its assigned cell.
--   2. A cell contains exactly two labelled points. In coordinates relative to the cell's lower left corner, one point has horizontal coordinate in $[0,433]$ and the other in $[847,1280]$. Their vertical coordinates belong to the same two intervals, in either order. The two points therefore lie in diagonally opposite corner squares of side $433$.
--
--   This is a finite-mesh version of the initial cell division in Kirchner and Wengerodt's study of the 36-circle packing. It identifies the possible location of a doubled cell even when points lie on subdivision lines.
-- source:
--   https://geodesic.mathdoc.fr/item/BAG_1987__25_138383/

import Definitions.hex_6b.hex_35.Def_CirclePackingConstants

namespace CirclePackingConstants
theorem thirty_six_sixth_cell_alternative (q : Fin 36 → Fin 7681 × Fin 7681)
    (h : ∀ i j : Fin 36, i≠j → (1536:ℤ)^2 <
      (|((q i).1.val:ℤ)-(q j).1.val|+1)^2 + (|((q i).2.val:ℤ)-(q j).2.val|+1)^2) :
    let band (a : Fin 6) (z : Fin 7681) (lo hi : ℕ) := 1280*a.val+lo≤z.val ∧ z.val≤1280*a.val+hi
    (∃ e : (Fin 6 × Fin 6) ≃ Fin 36, ∀ a b : Fin 6,
      band a (q (e (a,b))).1 0 1280 ∧ band b (q (e (a,b))).2 0 1280) ∨
    ∃ (a b : Fin 6) (i j : Fin 36), i≠j ∧ band a (q i).1 0 433 ∧ band a (q j).1 847 1280 ∧
      ((band b (q i).2 0 433 ∧ band b (q j).2 847 1280) ∨
       (band b (q j).2 0 433 ∧ band b (q i).2 847 1280)) ∧
      ∀ w, band a (q w).1 0 1280 ∧ band b (q w).2 0 1280 → w=i ∨ w=j := by sorry
end CirclePackingConstants
