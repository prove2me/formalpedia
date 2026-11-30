-- Prove2me | Theorems.hex_ba.hex_a9.Thm_RecoveryStorage3SUM_Tradeoff_moment_expand_general
-- name    : RecoveryStorage3SUM.Tradeoff.moment_expand_general
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:31:57.998055+00:00
-- url     : https://prove2.me/theorems/baa95e6c-1a5c-50db-a77b-b6808532a378
-- title:
--   Section 5.3, generalized: $\sum_S(a+b-c)^e=\sum_k\binom ek(-c)^{e-k}U_k$
-- statement:
--   Centred moments of a set of pairs via its power sums, for every exponent. This generalizes the expansion of $\Phi(c)$ in Section 5.3 (p.15).
--
--   Let $S$ be a finite set of integer pairs, $c$ an integer, and $e\ge0$. Then
--
--   $$\sum_{(a,b)\in S}(a+b-c)^e=\sum_{k=0}^{e}\binom ek(-c)^{e-k}\sum_{(a,b)\in S}(a+b)^k .$$
--
--   In Section 5.3, $S$ is the class of $r=c\bmod p$, i.e. the pairs $(a,b)\in A\times B$ with $a+b\equiv_pr$, and $U_k(r)=\sum_{(a,b)\in S}(a+b)^k$. For $e=2$ the identity is $\Phi(c)=U_2(r)-2c\,U_1(r)+c^2U_0(r)$, which lets the query procedure compute the check value $\Phi(c)$ in $O(1)$ time from arrays that do not depend on $c$. The general form shows that any centred moment $\sum_S(a+b-c)^e$ can be obtained in the same way, from $e+1$ target-independent power sums.
-- source:
--   Recovery Beats Storage: Improved Space for Preprocessed 3SUM, Section 5.3 ('Computing the check': expand (a+b-c)^2 = (a+b)^2 - 2c(a+b) + c^2, giving Phi(c) = U_2(r) - 2c U_1(r) + c^2 U_0(r)), p.15; generalized to all exponents e

import Mathlib

namespace RecoveryStorage3SUM.Tradeoff

/-- Generalization of the expansion `Φ(c) = U₂(r) - 2c U₁(r) + c² U₀(r)` of Section 5.3, p.15,
to every exponent `e` and every finite set `S` of pairs (e.g. the class of `r`):
`∑_{(a,b) ∈ S} (a + b - c)^e = ∑_{k ≤ e} C(e,k) (-c)^{e-k} ∑_{(a,b) ∈ S} (a + b)^k`. -/
theorem moment_expand_general (S : Finset (ℤ × ℤ)) (c : ℤ) (e : ℕ) :
    ∑ x ∈ S, (x.1 + x.2 - c) ^ e =
      ∑ k ∈ Finset.range (e + 1), (e.choose k : ℤ) * (-c) ^ (e - k) * ∑ x ∈ S, (x.1 + x.2) ^ k := by sorry

end RecoveryStorage3SUM.Tradeoff
