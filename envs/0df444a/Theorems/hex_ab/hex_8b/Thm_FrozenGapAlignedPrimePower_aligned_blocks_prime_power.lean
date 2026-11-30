-- Prove2me | Theorems.hex_ab.hex_8b.Thm_FrozenGapAlignedPrimePower_aligned_blocks_prime_power
-- name    : FrozenGapAlignedPrimePower.aligned_blocks_prime_power
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-29T04:16:19.235994+00:00
-- url     : https://prove2.me/theorems/ab8baa1a-8a29-5bff-bd1b-734c1fc1f70e
-- title:
--   Aligned two-block strict frozen-gap words of large prime-power macro length close only along periodic masks
-- statement:
--   Let $F_1(x)=(2187x+189)/2048$ and $F_2(x)=(59049x+5103)/65536$. Let $X,Y$ be words over $\{1,2\}$ with the same letter counts, common slope $A=3^p$ and denominator $D=2^K$ with $A<D$, and integer intercepts $B_X,B_Y$. Let $q$ be prime and $r\ge1$, assume every prime factor of $|B_Y-B_X|$ is less than $q^r$, and assume $q\ne D-A$ or $q\nmid B_Y-B_X$. If the word obtained by placing $Y$ at the masked positions and $X$ elsewhere among $q^r$ blocks has an integer fixed point, then the mask has period $q^{r-1}$. Proof: the prime-power support lemma shows $\gcd(\Phi_{q^r}(D,A),B_Y-B_X)$ divides $q$, and $q$ divides it only if $q\mid D-A$; hence the gcd is below $D-A$ (which is at least $2$), and the aligned-block periodicity theorem applies. In particular, for each pair $X\ne Y$, no primitive aligned macro word of prime-power length beyond the largest prime factor of $B_Y-B_X$ closes, apart from the stated edge case.
-- source:
--   Collatz frozen-gap project (private); rotation/interchange method after K. Knight, Discrete Math. 349 (2026), 114812, and rStation paper 4 v1 (Mahler), Lemma 2 and Corollary 1.

import Mathlib
import Definitions.hex_c9.hex_13.Def_FrozenGapBalancedWords

namespace FrozenGapAlignedPrimePower
open BalancedFrozenGap
theorem aligned_blocks_prime_power (X Y : List Bool)
    (hF : X.count false = Y.count false) (hT : X.count true = Y.count true)
    (hstrict : 3 ^ (7 * X.count false + 10 * X.count true) <
      2 ^ (11 * X.count false + 16 * X.count true))
    (q r : ℕ) (hq : q.Prime) (hr : 1 ≤ r)
    (hsmall : ∀ ℓ : ℕ, ℓ.Prime →
      ℓ ∣ ((((2 : ℚ) ^ (11 * Y.count false + 16 * Y.count true)) * wordMap Y 0).num -
          (((2 : ℚ) ^ (11 * X.count false + 16 * X.count true)) * wordMap X 0).num).natAbs →
      ℓ < q ^ r)
    (hedge : (q : ℤ) ≠ 2 ^ (11 * X.count false + 16 * X.count true) -
        3 ^ (7 * X.count false + 10 * X.count true) ∨
      ¬ (q : ℤ) ∣ ((((2 : ℚ) ^ (11 * Y.count false + 16 * Y.count true)) * wordMap Y 0).num -
          (((2 : ℚ) ^ (11 * X.count false + 16 * X.count true)) * wordMap X 0).num))
    (v : ℕ → Bool)
    (hfix : ∃ z : ℤ, wordMap (List.ofFn (fun i : Fin (q * q ^ (r - 1)) =>
      if v i.val then Y else X)).flatten (z : ℚ) = z) :
    ∀ i, i + q ^ (r - 1) < q * q ^ (r - 1) → v i = v (i + q ^ (r - 1)) := by sorry
end FrozenGapAlignedPrimePower
