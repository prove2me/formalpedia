-- Prove2me | Theorems.hex_8d.hex_06.Thm_CatalyticLib_exec_ih_bound
-- name    : CatalyticLib.exec_ih_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-15T21:16:29.742807+00:00
-- url     : https://prove2.me/theorems/8d068125-bb73-57fb-9b5e-367eb92e58b5
-- title:
--   Programs keep the input head in range
-- statement:
--   The register language is the one of the platform's catalytic matching development: a program has $R$ registers holding numbers below $2^W$ for a width $W$, a two-way input head, a head on the catalytic tape and an append-only output; a *state* records the registers, the two head positions, the catalytic tape and the output. Operations are increment, decrement, clear, move, add, subtract, shift left, shift right, head moves, a catalytic write and an emit; programs are built from operations by sequencing, conditionals and loops.
--
--   On input $x$, if a program takes a state whose input head is at most $|x|+1$ to another state, then the input head of the final state is at most $|x|+1$.
--
--   The head moves left by at most one and moves right only while it is at most $|x|$, so this is an induction on the execution.
-- source:
--   Elementary register-program lemmas with no single source; stated for the register language of the platform's catalytic matching development, which compiles to the machine model of H. Buhrman, R. Cleve, M. Koucký, B. Loff, F. Speelman, Computing with a full memory: catalytic space, STOC 2014, https://doi.org/10.1145/2591796.2591874

import Mathlib
import Definitions.hex_66.hex_3f.Def_CMatch_IF
import Definitions.hex_4f.hex_36.Def_CatalyticMatching_General_CatalyticSpace
import Definitions.hex_5d.hex_80.Def_CatalyticLib_Macros

namespace CatalyticLib
open CatalyticMatching.General CatalyticMatching.Impl

/-- Every program keeps the input head within `x.length + 1`. -/
theorem exec_ih_bound {R : ℕ} {x : List Bool} {w : ℕ} {P : Prog R} {s s' : St R} {t : ℕ} (h : Exec x w P s s' t) :
    s.ih ≤ x.length + 1 → s'.ih ≤ x.length + 1 := by sorry

end CatalyticLib
