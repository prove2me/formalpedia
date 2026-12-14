-- Prove2me | Theorems.hex_4a.hex_1e.Thm_CatalyticNC2_round_eq_of_valueWithin
-- name    : CatalyticNC2.round_eq_of_valueWithin
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-14T07:58:52.383261+00:00
-- url     : https://prove2.me/theorems/4a1e0bb3-2eac-5089-b87d-0445e82b2b87
-- title:
--   Synchronous unrolling: a gate of depth $j$ holds its value from round $j$ on
-- statement:
--   This is the correctness of the synchronous simulation of a circuit.
--
--   Let $C$ be an explicit fan-in-2 circuit, $x$ an input, and $g$ a gate. Suppose gate $g$ has depth at most $d$ and value $v$ on $x$; that is, the depth-bounded value $\operatorname{val}_d(C,x,g)$ is defined and equals $v$. Then in every round $t\ge d$ of the synchronous simulation, gate $g$ holds $v$:
--
--   $$\rho_t(g)=v\qquad\text{for all }t\ge d.$$
--
--   In particular, on a valid instance with depth bound $D$ every gate holds its true value after round $D$ and after every later round, so the number of rounds may be padded up to a multiple of the slab depth without changing any value.
-- source:
--   Ryan Williams (proofs by GPT and Claude, most writing by Gemini), NC2 is in Almost Catalytic Logspace, note dated December 13, 2026, https://people.csail.mit.edu/rrw/ai-findings/catalytic-logspace-circuits.pdf, p. 8, proof of Theorem 1, paragraph "Synchronous unrolling"

import Mathlib
import Definitions.hex_13.hex_1d.Def_CatalyticNC2_Circuit
import Definitions.hex_f4.hex_44.Def_CatalyticNC2_Rounds

namespace CatalyticNC2

theorem round_eq_of_valueWithin (C : Circuit) (x : List Bool) (d g : ℕ) (v : Bool)
    (h : C.valueWithin x d g = some v) :
    ∀ t, d ≤ t → C.round x t g = v := by sorry

end CatalyticNC2
