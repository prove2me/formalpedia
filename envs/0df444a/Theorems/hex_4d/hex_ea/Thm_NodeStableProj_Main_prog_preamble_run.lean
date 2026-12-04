-- Prove2me | Theorems.hex_4d.hex_ea.Thm_NodeStableProj_Main_prog_preamble_run
-- name    : NodeStableProj.Main.prog_preamble_run
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-03T19:45:32.682845+00:00
-- url     : https://prove2.me/theorems/4dea1363-e9e5-5226-8afc-142c9e1a54cf
-- title:
--   Release program: the whole preamble prepares the input of the projection program on the padded graph
-- statement:
--   Let `P` start with the preamble `preP`. Let `D ≥ 1`, `ε > 0`, `0 < δ < 1`, `vs` duplicate-free, all endpoints of `es` in `vs`, `B = sizeB (ε/2) (δ/2)` and `N = max(1, |vs| + sampK (ε/2) B (t 0))`. From the initial state of the release program, within `27(2B+1) + 39n + 40m + 8N + 200` steps (`n = |vs|`, `m = |es|`) the machine reaches position 238 with all registers and pointers zero, real memory holding `epsT D ε δ N` in cell 0, tape cursor `1+n`, and an integer memory satisfying `PreOut t D (dHat D ε δ N) N vs es`: it is laid out as the input of the projection program for parameters `D` and `dHat D ε δ N`, vertex set `{1,…,N}`, the relabelled edge list, and a table of length `N` that sends the position of each vertex back to its label.
-- source:
--   Theorem 3.5, Lemma B.1 and Appendices B and C of "Node Differential Privacy via Node-Stable Graph Projections" (STOC 2027 submission 1257), pp. 12, 30-35, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1257.pdf

import Mathlib
import Definitions.hex_5a.hex_84.Def_NodeStableProj_Main_ReleaseProgWrap

open MeasureTheory SmaleNinth NodeStableProj.Release
open NodeStableProj.ReleaseProg NodeStableProj.ReleaseProgG NodeStableProj.ReleaseProgE
open NodeStableProj.ReleaseProg5

namespace NodeStableProj.Main

theorem prog_preamble_run {P : Program} {t : ℕ → unitInterval}
    (hP : At P 0 preP) (D : ℕ) (ε δ : ℝ) (vs : List ℕ) (es : List (ℕ × ℕ))
    (hD : 1 ≤ D) (hε : 0 < ε) (hδ : 0 < δ) (hδ1 : δ < 1) (hnd : vs.Nodup)
    (hes : ∀ x ∈ natflat es, x ∈ vs) (B N : ℕ) (hB : B = sizeB (ε / 2) (δ / 2))
    (hN : N = max 1 (vs.length + sampK (ε / 2) B (t 0))) :
    To P t (27 * (2 * B + 1) + 39 * vs.length + 40 * es.length + 8 * N + 200)
      (releaseInit D ε δ vs es)
      (fun st => ∃ I1, st = mk 238 (fun _ => 0) (fun _ => 0) (M0f (epsT D ε δ N)) I1
        (1 + vs.length) ∧ PreOut t D (dHat D ε δ N) N vs es I1) := by sorry

end NodeStableProj.Main
