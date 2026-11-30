-- Prove2me | Theorems.hex_4e.hex_26.Thm_RecoveryStorage3SUM_Tradeoff_cong_overcount
-- name    : RecoveryStorage3SUM.Tradeoff.cong_overcount
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T10:31:32.177706+00:00
-- url     : https://prove2.me/theorems/4e2655ab-db95-5c71-9421-d659c275bafe
-- title:
--   Section 1.1: $\mathrm{cong}(c \bmod p)=\mathrm{count}(c)+\#\text{false positives}$
-- statement:
--   The residue-class count is the exact count plus the false positives, from Section 1.1, p.3.
--
--   Let $P\subseteq\mathbb Z\times\mathbb Z$ be a finite set of pairs (in the paper, $P=A'\times B'$), and let $p,c\in\mathbb Z$. Then
--
--   $$\bigl|\{(a,b)\in P:\ a+b\equiv c\ (\mathrm{mod}\ p)\}\bigr|=\bigl|\{(a,b)\in P:\ a+b=c\}\bigr|+\bigl|\{(a,b)\in P:\ a+b\ne c,\ a+b\equiv c\ (\mathrm{mod}\ p)\}\bigr| .$$
--
--   That is, $\mathrm{cong}(c\bmod p)=\mathrm{count}_{A'\times B'}(c)+\#\{\text{false positives of }c\}$. In particular $\mathrm{cong}(c\bmod p)$ is an overcount of $\mathrm{count}_{A'\times B'}(c)$, because it counts the entire class of $c\bmod p$ inside $A'\times B'$, including the pairs whose sum differs from $c$.
-- source:
--   Recovery Beats Storage: Improved Space for Preprocessed 3SUM, Section 1.1 ('the value cong(c mod p) is clearly an overcount of count_{A'×B'}(c), as it counts the entire class of (c mod p) within A'×B', including pairs whose sum differs from c; these pairs are called the false positives of c'), p.3

import Mathlib

namespace RecoveryStorage3SUM.Tradeoff

/-- Section 1.1, p.3 ("the value `cong(c mod p)` is clearly an overcount of `count_{A'×B'}(c)`,
as it counts the entire class of `(c mod p)` ... including pairs whose sum differs from `c`;
these pairs are called the false positives of `c`"): the class count is the exact count plus
the number of false positives. -/
theorem cong_overcount (P : Finset (ℤ × ℤ)) (p c : ℤ) :
    (P.filter (fun x => (x.1 + x.2) % p = c % p)).card =
      (P.filter (fun x => x.1 + x.2 = c)).card +
        (P.filter (fun x => x.1 + x.2 ≠ c ∧ (x.1 + x.2) % p = c % p)).card := by sorry

end RecoveryStorage3SUM.Tradeoff
