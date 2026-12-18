-- Prove2me | Theorems.hex_ce.hex_9a.Thm_InfoCausalityGW_proposition_A1
-- name    : InfoCausalityGW.proposition_A1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:38:58.595163+00:00
-- url     : https://prove2.me/theorems/ce9a505f-1529-5e57-8407-ea8643c8d0c7
-- title:
--   Proposition A1 — convergence of GW_n to L at a finite level
-- statement:
--   In a Bell scenario with $m_A,m_B$ inputs, $GW_n=L$ if $n+1\ge\min\{m_A,m_B\}$ (A2). More generally, every restriction of a behaviour in $GW_n$ to at most $n+1$ inputs for either party (all inputs of the other party kept) is local.
--
--   Differences from the source:
--   - encoding: a Bell scenario with inputs [m] and outputs [d] → arbitrary finite types IA, IB, OA, OB, each nonempty (Nonempty instances); reason: [m], [d] with m, d ≥ 1; a scenario without inputs or outputs has no measurements; only these empty degenerate scenarios are excluded
-- source:
--   arXiv:2610.06604v1, Proposition A1, p. 13

import Mathlib
import Definitions.hex_cb.hex_da.Def_InfoCausalityGW_Ghostworld

namespace InfoCausalityGW

open scoped BigOperators
open Classical

/-- **Proposition A1** (Convergence at finite level; arXiv:2610.06604v1, p. 13). In a Bell
scenario with `mA = |IA|`, `mB = |IB|` inputs, `GW_n = L` if `n + 1 ≥ min{mA, mB}` (A2). More
generally, every restriction of a behaviour in `GW_n` to at most `n + 1` inputs for either party
is local. -/
theorem proposition_A1 {IA IB OA OB : Type} [Fintype IA] [Fintype IB] [Fintype OA] [Fintype OB]
    [Nonempty IA] [Nonempty IB] [Nonempty OA] [Nonempty OB] :
    (∀ n : ℕ, min (Fintype.card IA) (Fintype.card IB) ≤ n + 1 →
      (GW n : Set (Behavior IA IB OA OB)) = LocalSet) ∧
    (∀ n : ℕ, ∀ P ∈ (GW n : Set (Behavior IA IB OA OB)),
      (∀ X' : Finset IA, X'.card ≤ n + 1 → restrictA P X' ∈ LocalSet) ∧
      (∀ Y' : Finset IB, Y'.card ≤ n + 1 → restrictB P Y' ∈ LocalSet)) := by sorry

end InfoCausalityGW
