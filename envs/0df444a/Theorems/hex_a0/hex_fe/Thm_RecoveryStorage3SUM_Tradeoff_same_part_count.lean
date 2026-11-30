-- Prove2me | Theorems.hex_a0.hex_fe.Thm_RecoveryStorage3SUM_Tradeoff_same_part_count
-- name    : RecoveryStorage3SUM.Tradeoff.same_part_count
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T21:52:02.444327+00:00
-- url     : https://prove2.me/theorems/a0feb33d-9f5f-52d4-ac64-c6938b0e9d2b
-- title:
--   Fact (a), Lemma 4.3: distinct elements share a part w.p. $\le 2/L$
-- statement:
--   Fact (a) in the proof of Lemma 4.3 (also used in Lemma 4.7), Section 4.1, p.11.
--
--   The set $A$ of $n=Ls$ elements is randomly partitioned into $L$ sets of equal size $s\ge1$. Model this by placing the elements in the slots $[n]=\{0,\dots,n-1\}$ via a uniformly random bijection, where slot $u$ belongs to part $\lfloor u/s\rfloor$. Then
--
--   $$\bigl|\{(u,v)\in[n]^2:\ u\ne v,\ \lfloor u/s\rfloor=\lfloor v/s\rfloor\}\bigr|=Ls(s-1)$$
--
--   and
--
--   $$L\cdot Ls(s-1)\le n(n-1).$$
--
--   For two distinct elements $a\ne a'$, the pair of their slots is uniform over the $n(n-1)$ ordered pairs of distinct slots. Hence
--
--   $$\Pr[a,a'\text{ lie in the same set}]=\frac{Ls(s-1)}{n(n-1)}\le\frac1L\le\frac2L,$$
--
--   which is fact (a) of Lemma 4.3 and the bound used in Lemma 4.7.
-- source:
--   Recovery Beats Storage: Improved Space for Preprocessed 3SUM, Section 4.1, proof of Lemma 4.3, fact (a), p.11; also proof of Lemma 4.7, p.12

import Mathlib

namespace RecoveryStorage3SUM.Tradeoff

/-- Fact (a) in the proof of Lemma 4.3 (also used in Lemma 4.7), p.11: `A` (with `n = L s`
elements) is split into `L` equal parts of size `s`, slot `u ∈ [n]` lying in part `⌊u / s⌋`.
Among the `n (n - 1)` ordered pairs of distinct slots, exactly `L s (s - 1)` lie in a common
part, and `L · L s (s - 1) ≤ n (n - 1)`; so for `a ≠ a'` placed in a uniformly random pair of
distinct slots, `Pr[same part] ≤ 1/L ≤ 2/L`. -/
theorem same_part_count (L s : ℕ) (hs : 0 < s) :
    ((Finset.range (L * s) ×ˢ Finset.range (L * s)).filter
        (fun x => x.1 ≠ x.2 ∧ x.1 / s = x.2 / s)).card = L * s * (s - 1) ∧
    L * (L * s * (s - 1)) ≤ (L * s) * (L * s - 1) := by sorry

end RecoveryStorage3SUM.Tradeoff
