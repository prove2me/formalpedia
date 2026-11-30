-- Prove2me | Theorems.hex_85.hex_75.Thm_RecoveryStorage3SUM_Tradeoff_exact_iff_certified
-- name    : RecoveryStorage3SUM.Tradeoff.exact_iff_certified
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T16:24:00.207263+00:00
-- url     : https://prove2.me/theorems/857538ef-8435-5622-9b53-de6fc12d9a0a
-- title:
--   Converse of Claim 5.1: $z(c)$ exact on $A\times B$ $\iff$ $\widehat\Phi(c)=\Phi(c)$
-- statement:
--   Certification is equivalent to exactness on the full sets, a converse to Claim 5.1, Section 5.3, p.15.
--
--   Let $\mathrm{cls}\subseteq\mathbb Z\times\mathbb Z$ be a finite set of pairs (the class of $r$), let $\mathrm{out}\subseteq\mathrm{cls}$ be the output of $\mathrm{Recover}(r)$, and let $c$ be a target. Then
--
--   $$|\mathrm{cls}|-\bigl|\{(a,b)\in\mathrm{out}: a+b\ne c\}\bigr|=\bigl|\{(a,b)\in\mathrm{cls}: a+b=c\}\bigr|\iff\sum_{(a,b)\in\mathrm{out}}(a+b-c)^2=\sum_{(a,b)\in\mathrm{cls}}(a+b-c)^2 .$$
--
--   The left side says that the value $z(c)$ computed with $A'=A$ and $B'=B$ is exact. The right side says that the run is certified, $\widehat\Phi(c)=\Phi(c)$. Claim 5.1 shows that certification implies exactness for all $A'\subseteq A$, $B'\subseteq B$. Conversely, exactness for the full sets already implies certification. So the check of Section 5.3 detects precisely the runs whose value is exact on $A\times B$.
-- source:
--   Recovery Beats Storage: Improved Space for Preprocessed 3SUM, Section 5.3, Claim 5.1 ('If the run is certified for c, then z_j(c) = count_{A'×B'}(c) for all A' ⊆ A and B' ⊆ B'), p.15 (converse direction for A'=A, B'=B)

import Mathlib

namespace RecoveryStorage3SUM.Tradeoff

/-- Converse of Claim 5.1, p.15: for `out ⊆ cls`, the value computed for the full sets,
`|cls| - |{x ∈ out : sum ≠ c}|`, equals the exact count `|{x ∈ cls : sum = c}|` if and only if
the run is certified, `Φ̂(c) = Φ(c)`. So certification is exactly exactness of `z(c)` for
`A' = A`, `B' = B`. -/
theorem exact_iff_certified (cls out : Finset (ℤ × ℤ)) (c : ℤ) (h : out ⊆ cls) :
    ((cls.card : ℤ) - (out.filter (fun x => x.1 + x.2 ≠ c)).card =
        (cls.filter (fun x => x.1 + x.2 = c)).card) ↔
      (∑ x ∈ out, (x.1 + x.2 - c) ^ 2) = ∑ x ∈ cls, (x.1 + x.2 - c) ^ 2 := by sorry

end RecoveryStorage3SUM.Tradeoff
