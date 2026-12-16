-- Prove2me | Theorems.hex_b3.hex_3c.Thm_Lu2026OA_lem_array
-- name    : Lu2026OA.lem_array
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T00:15:08.646628+00:00
-- url     : https://prove2.me/theorems/b33cc391-34d7-5f8c-87f6-b9bf49f79210
-- title:
--   Lemma 2.1: the array from a difference matrix with an adder is an OA(3, 6, v)
-- statement:
--   If D is a four-row difference matrix over G with adder w, the array with rows (a - d1j, a - d2j, b + d3j, b + d4j, -a - b, -a - b + wj) is an OA(3, 6, |G|), and for |G| odd it has a resolution.
-- source:
--   X.-N. Lu, Orthogonal arrays OA(3,6,v) exist for all odd v >= 5, arXiv:2612.20554 (2026), Lemma 2.1 (Ji and Yin)

import Definitions.hex_75.hex_d3.Def_Lu2026OA_Defs
import Mathlib

namespace Lu2026OA

theorem lem_array {G : Type} [AddCommGroup G] [Fintype G] (D : Fin 4 → G → G) (w : G → G)
    (hD : IsDiffMatrix 4 D) (hw : IsAdder D w) :
    IsOA 3 6 (arrayOf D w) ∧
      (Odd (Fintype.card G) → ∃ cls : G × G × G → G × G, IsResolution (arrayOf D w) cls) := by
  sorry

end Lu2026OA
