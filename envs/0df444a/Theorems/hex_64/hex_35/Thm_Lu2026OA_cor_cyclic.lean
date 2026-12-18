-- Prove2me | Theorems.hex_64.hex_35.Thm_Lu2026OA_cor_cyclic
-- name    : Lu2026OA.cor_cyclic
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T00:14:25.946529+00:00
-- url     : https://prove2.me/theorems/64357bfb-9b74-5cf0-93dc-a8ae65466183
-- title:
--   Corollary 4.4: cyclic groups whose order is not divisible by 9
-- statement:
--   For v >= 2 not divisible by 9, Z_v admits a four-row difference matrix with an adder if and only if v is odd and v >= 5.
-- source:
--   X.-N. Lu, Orthogonal arrays OA(3,6,v) exist for all odd v >= 5, arXiv:2612.20554 (2026), Corollary 4.4

import Definitions.hex_75.hex_d3.Def_Lu2026OA_Defs
import Mathlib

namespace Lu2026OA

theorem cor_cyclic (v : ℕ) (hv : 2 ≤ v) (h9 : ¬ 9 ∣ v) :
    HasDMAdder (ZMod v) ↔ Odd v ∧ 5 ≤ v := by
  sorry

end Lu2026OA
