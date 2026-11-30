-- Prove2me | Theorems.hex_b6.hex_29.Thm_RecoveryStorage3SUM_Tradeoff_class_contains_target
-- name    : RecoveryStorage3SUM.Tradeoff.class_contains_target
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:54:39.085722+00:00
-- url     : https://prove2.me/theorems/b629bcdc-bae9-4e38-b308-ced96b234101
-- title:
--   Lemma 4.6, lower side: an unmarked target gives $\mathrm{count}(c)\le|M_r|$
-- statement:
--   The unmarked pairs of the target's class always contain the representations of an unmarked target. This complements Lemma 4.6 (p.12).
--
--   Let $A,B$ be finite sets of integers, $C^\star$ the marked set, $p$ a modulus, and $c$ a target with $c\notin C^\star$. Let
--   $$M_r=\{(a,b)\in A\times B:\ (a+b)\bmod p=c\bmod p,\ a+b\notin C^\star\}$$
--   be the unmarked pairs of the residue class of $c$. Then every pair summing to $c$ lies in $M_r$:
--
--   $$\{(a,b)\in A\times B:\ a+b=c\}\subseteq M_r,\qquad\text{so}\qquad\mathrm{count}(c)\le|M_r| .$$
--
--   Lemma 4.6 bounds $|M_r|\le2n^\delta\log^2n$ with high probability. Its proof bounds the pairs summing to $c$ by $\mathrm{count}(c)<n^\delta\log^2n$, and the remaining pairs by a probabilistic argument over the prime. This statement shows that the first contribution is deterministic: for an unmarked light target it is present in full for every prime. So the bound of Lemma 4.6 cannot be improved below $\mathrm{count}(c)$, which can be as large as the light threshold.
-- source:
--   Recovery Beats Storage: Improved Space for Preprocessed 3SUM, Section 4.2, proof of Lemma 4.6 ('Pairs summing to c contribute at most n^delta log^2 n, since they contribute nothing when c is marked and at most count(c) < n^delta log^2 n when c is unmarked'), p.12; the unmarked case is attained for every prime

import Mathlib

namespace RecoveryStorage3SUM.Tradeoff

/-- Lower-bound counterpart of Lemma 4.6, p.12: if the target `c` is unmarked (`c ∉ C⋆`), then for
every modulus `p` all `count(c)` pairs summing to `c` lie in
`M_r = {(a, b) ∈ A × B : (a + b) mod p = c mod p, a + b ∉ C⋆}`, so `|M_r| ≥ count(c)` in every
run. Hence the contribution `count(c) < n^δ log² n` of the pairs summing to `c` in the bound
`|M_r| ≤ 2 n^δ log² n` is attained deterministically, whatever the prime. -/
theorem class_contains_target (A B Cs : Finset ℤ) (p c : ℤ) (hc : c ∉ Cs) :
    (A ×ˢ B).filter (fun x => x.1 + x.2 = c) ⊆
        (A ×ˢ B).filter (fun x => (x.1 + x.2) % p = c % p ∧ x.1 + x.2 ∉ Cs) ∧
      ((A ×ˢ B).filter (fun x => x.1 + x.2 = c)).card ≤
        ((A ×ˢ B).filter (fun x => (x.1 + x.2) % p = c % p ∧ x.1 + x.2 ∉ Cs)).card := by sorry

end RecoveryStorage3SUM.Tradeoff
