-- Prove2me | Theorems.hex_9c.hex_e2.Thm_BassanSimonSkermanSpiro2026_wheel_six_le
-- name    : BassanSimonSkermanSpiro2026.wheel_six_le
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-10T02:41:48.260979+00:00
-- url     : https://prove2.me/theorems/9ce25371-5ab8-505d-bfee-4a4e24db2ba3
-- title:
--   Proof of Corollary B.12: the wheel W_6 has conductance at most 5/9
-- statement:
--   The wheel on 6 vertices (a hub joined to a 5-cycle) has conductance at most 5/9.
-- source:
--   M. Bassan, D. G. Simon, F. Skerman and S. Spiro, What are the Possible Values of the Conductance of a Graph?, arXiv:2612.13221v1 (2026), Appendix B, proof sketch of Corollary B.12

import Definitions.hex_37.hex_27.Def_BassanSimonSkermanSpiro2026_Defs
import Mathlib

namespace BassanSimonSkermanSpiro2026

theorem wheel_six_le :
    conductance (SimpleGraph.fromRel (fun i j : Fin 6 =>
      i.val = 0 ∨ (1 ≤ i.val ∧ j.val = i.val + 1) ∨ (i.val = 5 ∧ j.val = 1))) ≤ 5 / 9 := by sorry

end BassanSimonSkermanSpiro2026
