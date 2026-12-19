-- Prove2me | Theorems.hex_cf.hex_d4.Thm_cert246Data_factorial_moment_pairs_50
-- name    : cert246Data.factorial_moment_pairs_50
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-18T19:22:04.69093+00:00
-- url     : https://prove2.me/theorems/cfd4e4c4-0400-53f0-a718-43ff9cdea11a
-- title:
--   Exact factorial moments in dimensions 49 and 50 for all 73,984 ordered signature pairs
-- statement:
--   Let $M_k(s,t)$ be the sum of $\prod_i(A_i+B_i)!$ over all embeddings of signatures $s,t$ in $k$ coordinates. For every $0\leq s,t<272$ the stored field at their triangular index equals $M_{49}(s,t)+2^{256}M_{50}(s,t)$, and $M_{49}(s,t)<2^{256}$.
-- source:
--   Axiom Math, PrimeGapsLib (Apache 2.0), https://github.com/AxiomMath/PrimeGapsLib/tree/1faa7b14e82ddebc2772dfb9153922f01b106477/PrimeGapsCert/Gap246/Certificate/Fast.lean, Data/Sound.lean, Sums.lean and Moments/ including LevelConcreteSound.lean. Combined and specialized to the verified row results, with symmetry for all ordered pairs.

import Definitions.hex_dd.hex_88.Def_PG246_FactorialMoments
import Definitions.hex_c2.hex_bd.Def_PG246_PairTable
open PrimeGaps PrimeGaps.Gap246 cert246Data

theorem cert246Data.factorial_moment_pairs_50 (s t : ℕ) (hs : s < 272) (ht : t < 272) :
    treeAt 7 127 512 (2 ^ 512 - 1) pairT (triIdx s t) =
       facMomentNat 49 (sigOf sigEnc s) (sigOf sigEnc t) +
       (facMomentNat 50 (sigOf sigEnc s) (sigOf sigEnc t)).shiftLeft 256 ∧
    facMomentNat 49 (sigOf sigEnc s) (sigOf sigEnc t) < 2 ^ 256 := by sorry
