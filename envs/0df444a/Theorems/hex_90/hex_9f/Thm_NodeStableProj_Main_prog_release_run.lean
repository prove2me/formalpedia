-- Prove2me | Theorems.hex_90.hex_9f.Thm_NodeStableProj_Main_prog_release_run
-- name    : NodeStableProj.Main.prog_release_run
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-03T19:45:42.392598+00:00
-- url     : https://prove2.me/theorems/909fe4b9-cdb3-5957-a368-3b1984a1bb0a
-- title:
--   Release program: on every tape it halts with the relabelled-back abstract projection output and the degree bound
-- statement:
--   Let `D ≥ 1`, `ε > 0`, `0 < δ < 1`, `vs` duplicate-free, all endpoints of `es` in `vs`, `B = sizeB (ε/2) (δ/2)` and `N = max(1, |vs| + sampK (ε/2) B (t 0))`. Let `G'` be a graph with vertex set `{1,…,N}` encoded by `(vs0, es')`, where `es'` is `es` with every endpoint `v` replaced by `psiT t vs N v`, and let `ρ` send `qv t N j + 1` to `vs_j` for every `j`. Then `relProg`, from its initial state on `D, ε, δ, (vs, es)` and tape `t`, within `[27(2B+1) + 39n + 40m + 8N + 200] + [72N + 266m + 47m⌈log₂ m⌉ + 81] + [14m + 14]` steps reaches a halted state whose decoded release output is the pair consisting of the image under `ρ` of the edge set `outE D̂ (lexEdges G') σ` and `D̂ = dHat D ε δ N`, where `σ` is the final state of the abstract algorithm with parameters `D, D̂`, threshold `(D+D̂)/2` and `epsT D ε δ N` on `aops N (lexEdges G')`, reading the tape shifted by `1 + n`.
-- source:
--   Theorem 3.5, Lemma B.1 and Appendices B and C of "Node Differential Privacy via Node-Stable Graph Projections" (STOC 2027 submission 1257), pp. 12, 30-35, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1257.pdf

import Mathlib
import Definitions.hex_5a.hex_84.Def_NodeStableProj_Main_ReleaseProgWrap

open MeasureTheory SmaleNinth NodeStableProj.Release
open NodeStableProj.ReleaseProg NodeStableProj.ReleaseProgG NodeStableProj.ReleaseProgE
open NodeStableProj.ReleaseProg5

namespace NodeStableProj.Main

theorem prog_release_run (D : ℕ) (ε δ : ℝ) (vs : List ℕ) (es : List (ℕ × ℕ)) (hD : 1 ≤ D) (hε : 0 < ε)
    (hδ : 0 < δ) (hδ1 : δ < 1) (hnd : vs.Nodup) (hes : ∀ x ∈ natflat es, x ∈ vs)
    (t : ℕ → unitInterval) (B N : ℕ) (hB : B = sizeB (ε / 2) (δ / 2))
    (hN : N = max 1 (vs.length + sampK (ε / 2) B (t 0))) (G' : Graph)
    (hV : G'.V = Finset.Icc 1 N) (vs0 : List ℕ)
    (henc : IsEncoding G' vs0 (es.map (Prod.map (psiT t vs N) (psiT t vs N)))) (ρ : ℕ → ℕ)
    (hρ : ∀ j (h : j < vs.length), ρ (qv t N j + 1) = vs[j]) :
    To relProg t (27 * (2 * B + 1) + 39 * vs.length + 40 * es.length + 8 * N + 200 +
        (72 * N + 266 * es.length + 47 * es.length * Nat.clog 2 es.length + 81) +
        (14 * es.length + 14))
      (releaseInit D ε δ vs es)
      (fun st => st.halted = true ∧ decodeRelease st =
        ((outE (dHat D ε δ N) (lexEdges G')
          (trun D (dHat D ε δ N) (((D : ℝ) + (dHat D ε δ N : ℕ)) / 2) (epsT D ε δ N)
            (fun i => t (1 + vs.length + i)) (aops N (lexEdges G')) 0 AS.init)).image
          (Sym2.map ρ), dHat D ε δ N)) := by sorry

end NodeStableProj.Main
