-- Prove2me | Theorems.hex_90.hex_6e.Thm_RecoveryStorage3SUM_Tradeoff_unclean_overcounts
-- name    : RecoveryStorage3SUM.Tradeoff.unclean_overcounts
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T17:21:34.705134+00:00
-- url     : https://prove2.me/theorems/906e13b6-a495-579b-ae5d-a46024d14eca
-- title:
--   Claim 4.9: without cleanness, $out=M_r$ still gives $z(c)>\mathrm{count}(c)$
-- statement:
--   Without cleanness even a perfect recovery overcounts, the necessity of the cleanness hypothesis in Claim 4.9, Section 4.3, p.13, and Section 1.1, p.4.
--
--   Let $\mathrm{cls}\subseteq\mathbb Z\times\mathbb Z$ be the class of $r$, let $C^\star$ be the marked set, let $M_r=\{y\in\mathrm{cls}: y_1+y_2\notin C^\star\}$, let $Q$ be the pairs of $A'\times B'$ in the class, and let $c$ be a target. If some $x\in Q$ has a marked sum $x_1+x_2\in C^\star$ with $x_1+x_2\ne c$, then
--
--   $$\mathrm{count}_{A'\times B'}(c)=\bigl|\{y\in Q: y_1+y_2=c\}\bigr|<|Q|-\bigl|\{y\in M_r\cap Q: y_1+y_2\ne c\}\bigr| .$$
--
--   The right side is the value $z_j(c)$ computed from a perfect output $\mathrm{out}=M_r$. In terms of equation (1), recovery removes only the unmarked false positives. The pairs with a marked sum other than $c$ (the middle term) remain, so $z_j(c)$ is exact only when this term vanishes, that is, when the run is clean for $c$.
-- source:
--   Recovery Beats Storage: Improved Space for Preprocessed 3SUM, Section 1.1, equation (1) and 'ensuring that the middle term vanishes is the third challenge', p.4; Claim 4.9 and its proof ('if moreover the run is clean for c, then no marked value other than c is congruent to c, so the last term is zero'), p.13

import Mathlib

namespace RecoveryStorage3SUM.Tradeoff

/-- Necessity of cleanness in Claim 4.9, p.13 (Section 1.1: "ensuring that the middle term
vanishes is the third challenge"): even if `Recover(r)` outputs all of `M_r` (the unmarked pairs
of the class `cls`), a pair `x ∈ Q` (pairs of `A' × B'` in the class) with a marked sum
`≠ c` makes `z(c) = |Q| - |{y ∈ M_r ∩ Q : sum ≠ c}|` strictly larger than
`count_{A'×B'}(c)`. -/
theorem unclean_overcounts (cls Q : Finset (ℤ × ℤ)) (marked : Finset ℤ) (c : ℤ) (x : ℤ × ℤ)
    (hxQ : x ∈ Q) (hxm : x.1 + x.2 ∈ marked) (hxc : x.1 + x.2 ≠ c) :
    ((Q.filter (fun x => x.1 + x.2 = c)).card : ℤ) <
      (Q.card : ℤ) - (((cls.filter (fun x => x.1 + x.2 ∉ marked)) ∩ Q).filter
        (fun x => x.1 + x.2 ≠ c)).card := by sorry

end RecoveryStorage3SUM.Tradeoff
