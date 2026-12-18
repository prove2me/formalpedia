-- Prove2me | Theorems.hex_73.hex_ff.Thm_Lu2026OA_cor_dm
-- name    : Lu2026OA.cor_dm
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T00:14:46.487956+00:00
-- url     : https://prove2.me/theorems/73ff4c13-013b-5143-8252-83106b0c5357
-- title:
--   Corollary 4.3: orders of abelian groups with a four-row difference matrix with an adder
-- statement:
--   For v >= 2, some abelian group of order v admits a four-row difference matrix with an adder if and only if v >= 4 and v is not 2 mod 4.
-- source:
--   X.-N. Lu, Orthogonal arrays OA(3,6,v) exist for all odd v >= 5, arXiv:2612.20554 (2026), Corollary 4.3

import Definitions.hex_75.hex_d3.Def_Lu2026OA_Defs
import Mathlib

namespace Lu2026OA

theorem cor_dm (v : ℕ) (hv : 2 ≤ v) :
    (∃ (G : Type) (_ : AddCommGroup G) (_ : Fintype G), Fintype.card G = v ∧ HasDMAdder G) ↔
      4 ≤ v ∧ v % 4 ≠ 2 := by
  sorry

end Lu2026OA
