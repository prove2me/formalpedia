-- Prove2me | Theorems.hex_77.hex_7f.Thm_ExactPatternStream_ImplementationProof_batch_terminal_probe
-- name    : ExactPatternStream.ImplementationProof.batch_terminal_probe
-- status  : Proved
-- author  : @cecece
-- created : 2026-12-02T21:48:46.498512+00:00
-- url     : https://prove2.me/theorems/777fa9fa-2cde-51af-90c7-c6d8551d97ef
-- title:
--   The final probe and digest of batch pattern training
-- statement:
--   Let $P$ and $T$ be strings of lengths $1\le m\le n\le 2m$ over an alphabet of size $\sigma$. Fix the hierarchy seeds and a residual fingerprint point $a\in\mathbb Z/p\mathbb Z$. Write $h$ for the last level of the resulting hierarchy and choose a starting level $j$ with a training budget $f$ satisfying
--   $$j\le h\le j+f.$$
--   Start batch training on the head and tail of level $j$, with any previously learned row list and the zero initial digest. Its final probe and digest equal the pair obtained by a single discovery scan of the head and tail at level $h$. This identifies the terminal state that the pattern pass must produce.
-- source:
--   Gawrychowski, Janczewski, Jin and Nelson, An Improved Streaming Algorithm for Exact Pattern Matching, STOC 2027 submission 1330, §9, Lemma 9.2, p. 29 (PDF p. 30). Derived implementation lemma in Stage/TrainingTerminalProbe.lean, line 11, batch_terminal_probe.

import Definitions.hex_d5.hex_64.Def_ExactPatternStream_StreamingImplementation

open ExactPatternStream
open ExactPatternStream.ImplementationProof
open OnlineReport SoundProof CompletenessProof Dispatch

theorem ExactPatternStream.ImplementationProof.batch_terminal_probe {σ p : ℕ} (P T : List (Fin σ)) (seed : Seeds σ P.length)
    (a : ZMod p) (hm : 1≤ P.length) (hmn : P.length≤ T.length) (hn : T.length≤2*P.length)
    (fuel j : ℕ) (reach : j≤ topIndex (seededBuild P T seed))
    (cap : topIndex (seededBuild P T seed)≤ j+fuel) (rows : List LearnedRow) :
    let B := seededBuild P T seed
    let L := lvl B j
    let D := lvl B (topIndex B)
    let z := batchTraining (canonicalRowInstaller seed T.length) a fuel L.i L.w rows
      (.symbol (patternHead L)) (0,0) (patternTail L)
    (z.probe,z.digest)=(discoverDigest a (.symbol (patternHead D)) (0,0) (patternTail D)).1 := by sorry
