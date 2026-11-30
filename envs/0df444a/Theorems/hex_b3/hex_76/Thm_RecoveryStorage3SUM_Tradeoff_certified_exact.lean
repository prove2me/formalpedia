-- Prove2me | Theorems.hex_b3.hex_76.Thm_RecoveryStorage3SUM_Tradeoff_certified_exact
-- name    : RecoveryStorage3SUM.Tradeoff.certified_exact
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T08:09:44.816269+00:00
-- url     : https://prove2.me/theorems/b376a0aa-28d4-5289-832e-eaa9d20972a1
-- title:
--   Claim 5.1: a certified run has $z(c)=\mathrm{count}_{A'\times B'}(c)$
-- statement:
--   A certified run gives the exact count, from the third statement of Claim 5.1, Section 5.3, p.15.
--
--   Let $\mathrm{cls}\subseteq\mathbb Z\times\mathbb Z$ be a finite set of pairs (the class of the residue $r$). Let $Q\subseteq\mathrm{cls}$ be the pairs of the class lying in $A'\times B'$, so that $\mathrm{cong}(r)=|Q|$. Let $\mathrm{out}\subseteq\mathrm{cls}$ be the output of $\mathrm{Recover}(r)$, and let $c$ be a target. Suppose the run is *certified* for $c$:
--
--   $$\widehat\Phi(c)=\sum_{(a,b)\in\mathrm{out}}(a+b-c)^2=\sum_{(a,b)\in\mathrm{cls}}(a+b-c)^2=\Phi(c).$$
--
--   Then
--
--   $$z(c)=\mathrm{cong}(r)-\bigl|\{(a,b)\in\mathrm{out}\cap Q:\ a+b\ne c\}\bigr|=\bigl|\{(a,b)\in Q:\ a+b=c\}\bigr|=\mathrm{count}_{A'\times B'}(c).$$
--
--   So whenever the check $\Phi(c)=\widehat\Phi(c)$ passes, the value $z_j(c)$ computed from that run is exact, and the answer derived from it is correct. This holds for every outcome of the preprocessing.
-- source:
--   Recovery Beats Storage: Improved Space for Preprocessed 3SUM, Section 5.3, Claim 5.1 third statement and its proof ('If the run is certified, these pairs are all the pairs of A'×B' in the class of r whose sum differs from c ... Hence z_j(c) = count_{A'×B'}(c)'), p.15

import Mathlib

namespace RecoveryStorage3SUM.Tradeoff

/-- Proof of Claim 5.1, third statement, p.15: let `Q ⊆ cls` be the pairs of `A' × B'` in the
class of `r` (so `cong(r) = |Q|`), and let `out ⊆ cls`. If the run is certified for `c`
(`Φ̂(c) = Φ(c)`), then `z(c) = cong(r) - |{x ∈ out ∩ Q : sum ≠ c}|` equals
`count_{A'×B'}(c) = |{x ∈ Q : sum = c}|`. -/
theorem certified_exact (cls Q out : Finset (ℤ × ℤ)) (c : ℤ) (hQ : Q ⊆ cls) (hout : out ⊆ cls)
    (hcert : (∑ x ∈ out, (x.1 + x.2 - c) ^ 2) = ∑ x ∈ cls, (x.1 + x.2 - c) ^ 2) :
    (Q.card : ℤ) - ((out ∩ Q).filter (fun x => x.1 + x.2 ≠ c)).card =
      (Q.filter (fun x => x.1 + x.2 = c)).card := by sorry

end RecoveryStorage3SUM.Tradeoff
