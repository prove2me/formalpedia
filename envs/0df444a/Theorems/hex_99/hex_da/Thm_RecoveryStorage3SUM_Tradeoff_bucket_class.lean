-- Prove2me | Theorems.hex_99.hex_da.Thm_RecoveryStorage3SUM_Tradeoff_bucket_class
-- name    : RecoveryStorage3SUM.Tradeoff.bucket_class
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T21:19:16.166703+00:00
-- url     : https://prove2.me/theorems/99dac977-009b-5e66-80ad-83fe65acc0d0
-- title:
--   Section 3: $\{b: a+b\equiv r\}$ is the bucket $B_{(r-a)\bmod p}$
-- statement:
--   Bucketing $B$ by residue, Section 3 (overview, p.4) and the expansion step of Recover (Algorithm 2).
--
--   Let $B\subseteq\mathbb Z$ be finite, let $p,a,r\in\mathbb Z$ with $0\le r<p$, and for a residue $u$ let $B_u=\{b\in B:\ b\bmod p=u\}$. Then
--
--   $$\{b\in B:\ (a+b)\bmod p=r\}=B_{(r-a)\bmod p}.$$
--
--   Once a preimage with first coordinate $a$ has been recovered, all pairs $(a,\hat b)$ of the residue class $r$ can be listed by reading the single bucket $B_{(r-a)\bmod p}$. It suffices to store $B$ bucketed by residue modulo $p$.
--
--   **Formalization Note** Residues are the integer `%`, which lies in $[0,p)$ for $p>0$.
-- source:
--   Recovery Beats Storage: Improved Space for Preprocessed 3SUM, Section 3 overview (recovering all pairs (a, b^) with b^ ≡ b mod p by storing B bucketed by residue), p.4; Algorithm 2 expansion

import Mathlib

namespace RecoveryStorage3SUM.Tradeoff

/-- Section 3, p.4, and Algorithm 2 (expansion): for a residue `r ∈ [p]` and a recovered first
coordinate `a`, the elements `b ∈ B` with `(a + b) mod p = r` are exactly the bucket
`B_{(r - a) mod p}` of `B` by residue modulo `p`. -/
theorem bucket_class (B : Finset ℤ) (p a r : ℤ) (hr0 : 0 ≤ r) (hrp : r < p) :
    B.filter (fun b => (a + b) % p = r) = B.filter (fun b => b % p = (r - a) % p) := by sorry

end RecoveryStorage3SUM.Tradeoff
