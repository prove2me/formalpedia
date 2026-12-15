-- Prove2me | Theorems.hex_c1.hex_1e.Thm_XYSort_band_sampling
-- name    : XYSort.band_sampling
-- status  : Proved
-- author  : @orz
-- created : 2026-12-15T21:04:24.113005+00:00
-- url     : https://prove2.me/theorems/c11e18ce-fac7-5e86-91e9-312aafa65d13
-- title:
--   Row and column scale coverage for sorting $X+Y$ (Claim 6.3)
-- statement:
--   Let $N=n^2$, $\ell=\lceil\log_2(2n)\rceil$, $L=\ell^2$ and $r=L^{10}$. Fix any ranking of the $N$ cells. Call two cells neighbors when their ranks differ by between $L^5$ and $L^6$, inclusive. Sample a uniform subset of size $\lfloor(N+1)/L^4\rfloor$, encoded as the zeros of a uniform labeling by $0,\ldots,L^4-1$ conditioned on the zero count.
--
--   Consider integer lists $A,B$ whose sums $a_{ij}=A_i+B_j$ are distinct and have pairwise differences of magnitude less than $2^N$. For each cell $p$ allow a list of at most $18L^2$ records. If two sampled cells are neighbors, both must record their scale $\sigma(p,q)=\lfloor\log_2|a_p-a_q|\rfloor$. A cell keeps a scale if it occurs at least $n/(4r^2)$ times among all records in its row or its column, counting repetitions.
--
--   For sufficiently large $n$, with probability at least $1-n^{-9}$, simultaneously for all such integer lists and records,
--
--   $$\big|\{p:\text{no neighbor }q\text{ has its scale }\sigma(p,q)\text{ kept at }p\}\big|\le 20N/L.$$
--
--   The simultaneous assertion allows the integer lists and records to depend on the sample.
-- source:
--   Or Zamir, Sorting X + Y in O(n² log log n) Time, https://zamir.prof/pub/xysort.pdf, pp. 16–17, Claim 6.3. The sample is encoded by labels conditioned on the prescribed number of zeros. This version makes the record-size and recording hypotheses explicit and bounds the exceptional set by 20N/L. The probability bound concerns the matching event alone.

import Definitions.hex_5b.hex_2d.Def_XYRecords
import Definitions.hex_77.hex_ad.Def_XYSample
import Mathlib.Data.Real.Basic
import Mathlib.Order.Filter.AtTopBot.Basic

open XYSort Finset Filter

theorem XYSort.band_sampling :
    ∀ᶠ n : ℕ in atTop,
      let L := (Nat.clog 2 (2*n))^2
      let d := L^4
      ∃ _inst : NeZero d, ∀ a : Cell n → ℕ, Function.Injective a → (∀ p, a p < n^2) →
        let Ω := univ.filter fun x : Cell n → Fin d => sampleSize x = (n^2+1)/d
        let inBand := fun p q : Cell n =>
          (a p + L^5 ≤ a q ∧ a q ≤ a p + L^6) ∨ (a q + L^5 ≤ a p ∧ a p ≤ a q + L^6)
        0 < Ω.card ∧
        ∃ bad ⊆ Ω, (bad.card : ℝ) / Ω.card ≤ 1 / (n:ℝ)^9 ∧
          ∀ x ∈ Ω, x ∉ bad → ∀ A B : Fin n → ℤ, Function.Injective (val A B) →
          (∀ p q, (val A B p - val A B q).natAbs < 2^(n^2)) →
          let scale := fun p q => Nat.log 2 (val A B p - val A B q).natAbs
          ∀ R : Cell n → List ℕ, (∀ p, (R p).length ≤ 18*L^2) →
          (∀ p q, x p = 0 → x q = 0 → inBand p q → scale p q ∈ R p) →
          ∃ missed : Finset (Cell n), missed.card ≤ 20*n^2/L ∧
            ∀ p ∉ missed, ∃ q, inBand p q ∧ kept R (L^10) p (scale p q) := by sorry
