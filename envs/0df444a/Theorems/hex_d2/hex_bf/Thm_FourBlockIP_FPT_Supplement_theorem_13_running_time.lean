-- Prove2me | Theorems.hex_d2.hex_bf.Thm_FourBlockIP_FPT_Supplement_theorem_13_running_time
-- name    : FourBlockIP.FPT.Supplement.theorem_13_running_time
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T17:56:55.241017+00:00
-- url     : https://prove2.me/theorems/d2bff128-85c0-458f-8f25-113fec721bc9
-- title:
--   Theorem 2's bound at the fair-matching parameters is $2^{2^{2^{O(k)}}}\cdot|\mathcal C|\log^{O(1)}|\mathcal C|\cdot\log^{O(1)}|U|$ (Koutecký–Lassota–Ligthart, proof of Theorem 13)
-- statement:
--   For every constant $c$ there are constants $a$ and $e$ with the following property. Let $I$ be an instance of Max-Min Fair Matching with size constraints with $|V|=k$, colour set $\mathcal C$ and left side $U$, normalized so that $0\le q^-\le|U|$, $0\le q^+\le|U|$ and $\ell\le|U|$, and let $\mathcal P(I)$ be its 4-block formulation (15)–(17) (with $n=|\mathcal C|$, $p=2k$, $r=k$, $s=2^k+k$, $t=k2^{k-1}+k$, $\Delta=1$). Then the running-time bound of Theorem 2 with constant $c$, evaluated on $\mathcal P(I)$, satisfies
--
--   $$\mathrm{bound}_c(\mathcal P(I))\le 2^{2^{2^{a(k+1)}}}\cdot\max\{|\mathcal C|,1\}\cdot\log_2^{\,e}(|\mathcal C|+2)\cdot\log_2^{\,e}(|U|+2).$$
--
--   This is the final computation in the proof of Theorem 13: every block dimension depends on $k$ only, so the parameter-dependent part of Theorem 2's bound is triply exponential in $k$, while the box width $\|u-l\|_\infty\le|U|$ contributes only polylogarithmically.
--
--   **Formalization Note** $\mathrm{bound}_c$ is the mission's `goalBound c` (the bound $2^{(c(\bar r+s)\bar\Delta)^{\bar r(\bar r+s)}\bar p+c\bar p^2\log(\bar p+2)}\cdot c\,N\log^c(N+2)\log^c(\|u-l\|_\infty+2)$ with $N=\max(t,1)\max(n,1)$) and $\mathcal P(I)$ is the published `fmInstance I`. The normalization is assumed explicitly; see the related mission insight on capping $q^-$.
-- source:
--   M. Koutecký, A. Lassota, K. Ligthart, 4-Block Integer Programming is in FPT (mission source), p. 21, proof of Theorem 13: 'the IP is a 4-block IP with n=|C|, p=2k, r=k, s=2^k+k, t=k2^{k−1}+k, and Δ=1, and after the normalization above ∥u−l∥∞ ≤ |U|. Theorem 2 with the zero objective solves it in time 2^{O(2^k+2k)k(2^k+2k)}·2k+O(k² log k) · tn log^{O(1)}(tn) · log^{O(1)}|U| = 2^{2^{2^{O(k)}}} · |C| log^{O(1)}(|C|) · log^{O(1)}(|U|).'

import Mathlib
import Definitions.hex_a7.hex_67.Def_FourBlockIP_FPT_Framework
import Definitions.hex_a4.hex_0c.Def_FourBlockIP_FPT_Supplement_FairMatchingIP

namespace FourBlockIP.FPT.Supplement

open FourBlockIP.FPT

theorem theorem_13_running_time (c : ℕ) : ∃ a e : ℕ, ∀ I : FairMatchingInstance,
    0 ≤ I.qMinus → I.qMinus ≤ (I.nU : ℤ) → 0 ≤ I.qPlus → I.qPlus ≤ (I.nU : ℤ) → I.ell ≤ I.nU →
    goalBound c (fmInstance I) ≤
      2 ^ (2 ^ (2 ^ (a * (I.k + 1)))) * max I.nC 1 *
        (Nat.log 2 (I.nC + 2)) ^ e * (Nat.log 2 (I.nU + 2)) ^ e := by sorry

end FourBlockIP.FPT.Supplement
