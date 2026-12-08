-- Prove2me | Theorems.hex_5c.hex_3e.Thm_Sabau2026_prop1a
-- name    : Sabau2026.prop1a
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-08T07:20:59.901576+00:00
-- url     : https://prove2.me/theorems/5c3e1307-f8ee-50ee-b6b9-f31d3386e005
-- title:
--   Proposition 1(a): $-I+W$ is totally Hurwitz
-- statement:
--   Every principal submatrix of $-I+W$ is Hurwitz.
-- source:
--   S. Sabau, A counterexample to a conjecture on the global exponential stability of linear-threshold networks, arXiv:2612.10134v1 (2026), Proposition 1(a) and Table 1

import Definitions.hex_71.hex_b4.Def_Sabau2026_Defs
import Mathlib

namespace Sabau2026

theorem prop1a : TotallyHurwitz (-1 + W0) := by sorry

end Sabau2026
