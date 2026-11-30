-- Prove2me | Theorems.hex_a8.hex_32.Thm_APSCounting893_Main_padded_crt_dyadic_comparison_criterion
-- name    : APSCounting893.Main.padded_crt_dyadic_comparison_criterion
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T10:08:41.583207+00:00
-- url     : https://prove2.me/theorems/a832bb53-b04e-5453-a89d-91901d511c58
-- title:
--   Exact CRT comparison from padded dyadic sums
-- statement:
--   Let $S_B$ be the odd primes at most $B$, let $M=\prod_{p\in S_B}p$, and let $N>B$. For each prime $p\in S_B$, choose a cofactor inverse $h_p$ satisfying
--   $$
--   C_{B,p}h_p\equiv1\pmod p.
--   $$
--   The values of $h_i$ at other indices are unrestricted. For integers $X,Y<M$, define padded dyadic sums
--   $$
--   A_X=\sum_{i<N,\ i\in S_B}\left\lfloor\frac{(X\bmod i)h_i\,2^H}{i}\right\rfloor,
--   \qquad
--   A_Y=\sum_{i<N,\ i\in S_B}\left\lfloor\frac{(Y\bmod i)h_i\,2^H}{i}\right\rfloor.
--   $$
--   If $2M(N+1)<2^H$, then
--   $$
--   X<Y\iff ((A_X+N+1)\bmod2^H)+(N+1)<(A_Y+N+1)\bmod2^H.
--   $$
--
--   Thus an ordinary binary index range can replace an enumeration of primes in the CRT comparison, with the truncation margin determined by the whole range. The statement includes empty prime bases and does not require positive inverse representatives.
-- source:
--   Hesse, Allender and Barrington, Uniform Constant-Depth Threshold Circuits for Division and Iterated Multiplication, JCSS 65(4), 2002, Section 4, Lemma 4.3 and its displayed CRT fractional-sum proof, pp. 9–10, https://www.cs.rutgers.edu/~allender/papers/division.pdf. Explicit dyadic error margin and padding by unit moduli implement the same identity for implicit binary-indexed sums.

import Definitions.hex_cd.hex_10.Def_APSCounting893_Main_CRTPrimeProducts
set_option autoImplicit false
open APSCounting893.Main

theorem APSCounting893.Main.padded_crt_dyadic_comparison_criterion (B N H X Y : ℕ) (hBN : B < N)
    (h : Fin N → ℕ)
    (hinv : ∀ i : Fin N,i.val ∈ crtOddPrimeModuli B →
      ((crtOddPrimeCofactor B i.val)*h i)%i.val=1%i.val)
    (hX : X < crtOddPrimeProduct B) (hY : Y < crtOddPrimeProduct B)
    (hprecision : 2*crtOddPrimeProduct B*(N+1) < 2^H) :
    let A := ∑ i : Fin N,if i.val ∈ crtOddPrimeModuli B then ((X%i.val)*h i)*2^H/i.val else 0
    let C := ∑ i : Fin N,if i.val ∈ crtOddPrimeModuli B then ((Y%i.val)*h i)*2^H/i.val else 0
    X < Y ↔ (A+(N+1))%2^H+(N+1) < (C+(N+1))%2^H := by sorry
