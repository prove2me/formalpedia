-- Prove2me | Theorems.hex_54.hex_ee.Thm_NodeStableProj_Main_prog_main_run
-- name    : NodeStableProj.Main.prog_main_run
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-03T19:45:20.15966+00:00
-- url     : https://prove2.me/theorems/54ee2e49-6202-589f-aea4-279d63370c4a
-- title:
--   Projection program on a sorted edge list: its run on any tape computes the abstract algorithm in 72n + 240m + 40 steps
-- statement:
--   Let `P` contain `mainB K` at position `K`. Let `D, D̂, n` be naturals, `ε` a real, `vs` a list of length `n`, and `l` a list of pairs `(u,v)` with `1 ≤ u < v ≤ n`. Let the integer memory `I` agree with the layout `[D, D̂, n, |l|, vs…, endpoints of l…]` on all addresses up to `4+n+2|l|` (`Agree`). Starting at position `K` with zero registers and pointers, real memory holding `ε` in cell 0, integer memory `I` and tape cursor 0, on every tape `t`, within `72n + 240|l| + 40` steps the machine reaches a state satisfying `MPost' D̂ n l I σ`, where `σ` is the final state of the abstract algorithm `trun` with threshold `(D+D̂)/2` on the operations `aops n l`: the state is halted, pointer 1 holds `4+n+2|l|`, the input cells `0 ≤ z < 4+n+2|l|` are unchanged, and the stored output list has edge set `outE D̂ l σ`.
-- source:
--   Theorem 3.5, Lemma B.1 and Appendices B and C of "Node Differential Privacy via Node-Stable Graph Projections" (STOC 2027 submission 1257), pp. 12, 30-35, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1257.pdf

import Mathlib
import Definitions.hex_20.hex_54.Def_NodeStableProj_Main_ReleaseProgCore

open MeasureTheory SmaleNinth
open NodeStableProj.ReleaseProg NodeStableProj.ReleaseProgG NodeStableProj.ReleaseProgE

namespace NodeStableProj.Main

theorem prog_main_run {P : Program} {t : ℕ → unitInterval}
    {K : ℕ} (hPm : At P K (mainB K)) (D Dh n : ℕ) (ε : ℝ) (vs : List ℕ)
    (l : List (ℕ × ℕ)) (hvs : vs.length = n)
    (hl : ∀ p ∈ l, 1 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ n) (I : ℤ → ℤ) (hI : Agree D Dh n vs l I) :
    To P t (72 * n + 240 * l.length + 40) (mk K (fun _ => 0) (fun _ => 0) (M0f ε) I 0)
      (fun st => MPost' Dh n l I
        (trun D Dh (((D : ℝ) + Dh) / 2) ε t (aops n l) 0 AS.init) st) := by sorry

end NodeStableProj.Main
