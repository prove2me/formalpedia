-- Prove2me | Theorems.hex_73.hex_7e.Thm_Riemann1859_critical_strip
-- name    : Riemann1859.critical_strip
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T11:48:58.879204+00:00
-- url     : https://prove2.me/theorems/737e76d5-0a85-5ab0-affb-21e5e9981877
-- title:
--   Nontrivial zeros lie in the open critical strip
-- statement:
--   If $s\in\mathbb C$ is a zero of the Riemann zeta function that is not a negative even integer or the point $s=1$, then $0<\operatorname{Re}s<1$.
-- source:
--   Workspace proof corpus `prove2me-lean-everything/submitted-solutions/`, with interfaces using Mathlib completed-zeta definitions at revision 0df444a360eaa60ab8c11dca51a86af692955474 (https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/NumberTheory/LSeries). The reconstructed bundle was validated by compiling all 11 supplied solutions unchanged and comparing their target types directly. Source file: `Solutions/Sol_Riemann1859_critical_strip.lean`.

import Definitions.hex_a1.hex_9c.Def_Riemann1859_Defs
import Mathlib

open Riemann1859 Complex Filter Topology

theorem Riemann1859.critical_strip (s : ℂ) (hz : riemannZeta s = 0) (hnt : ¬∃ n : ℕ, s = -2 * (n + 1))
    (h1 : s ≠ 1) : 0 < s.re ∧ s.re < 1 := by sorry
