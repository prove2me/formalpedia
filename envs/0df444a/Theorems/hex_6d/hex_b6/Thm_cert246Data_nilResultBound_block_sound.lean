-- Prove2me | Theorems.hex_6d.hex_b6.Thm_cert246Data_nilResultBound_block_sound
-- name    : cert246Data.nilResultBound_block_sound
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-18T19:12:25.293183+00:00
-- url     : https://prove2.me/theorems/6db64f38-efd2-56b0-acdc-4bd4b03ad888
-- title:
--   Correctness of the packed moment reconstruction and predecessor bound check
-- statement:
--   Suppose the packed leaf mask satisfies $m+1=2^c$. If the reconstruction check succeeds on the triangular rows $a\leq t<b$ starting at offset $a(a+1)/2$, then for every $s\leq t$ in those rows the stored field equals the reconstructed pair, and the reconstructed predecessor is strictly less than $2^w$, where $w$ is the output width.
-- source:
--   Axiom Math, PrimeGapsLib (Apache 2.0), https://github.com/AxiomMath/PrimeGapsLib/tree/1faa7b14e82ddebc2772dfb9153922f01b106477/PrimeGapsCert/Gap246/Sums.lean and Moments/{TableSound,BoundSound}.lean. Combined the triangular scan lemmas and made the starting index explicit.

import Definitions.hex_10.hex_cd.Def_PG246_Arithmetic
import Mathlib.Algebra.BigOperators.Intervals

theorem cert246Data.nilResultBound_block_sound
    {outWidth pairCs pairPmask pairWidth pairMask coeffT maxLevel sigEnc : ℕ}
    {shifts pmasks widths masks : Lean.RArray ℕ} {trees : Lean.RArray (Lean.RArray ℕ)}
    {resultTree : Lean.RArray ℕ} {tLo tHi index : ℕ}
    (hpairPmask : pairPmask + 1 = 2 ^ pairCs) (hindex : index = tLo * (tLo + 1) / 2)
    (h : cert246Data.nilResultBoundLevelsCheck outWidth pairCs pairPmask pairWidth
      pairMask coeffT maxLevel sigEnc shifts pmasks widths masks trees resultTree
      tLo tHi index = true) :
    ∀ t, tLo ≤ t → t < tHi → ∀ s ≤ t,
      cert246Data.treeAt pairCs pairPmask pairWidth pairMask resultTree
          (cert246Data.triIdx s t) =
          (cert246Data.nilMomentPairPredLevels outWidth coeffT maxLevel sigEnc
            shifts pmasks widths masks trees s t).1 ∧
        (cert246Data.nilMomentPairPredLevels outWidth coeffT maxLevel sigEnc
            shifts pmasks widths masks trees s t).2 < 2 ^ outWidth := by sorry
