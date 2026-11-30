-- Prove2me | Theorems.hex_a8.hex_1d.Thm_RecoveryStorage3SUM_Tradeoff_sumset_size_sharp
-- name    : RecoveryStorage3SUM.Tradeoff.sumset_size_sharp
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:56:58.919402+00:00
-- url     : https://prove2.me/theorems/a81d00fc-05dc-5135-b23c-06a1f939987a
-- title:
--   Lemma 4.1, sharpness: $|A+B|\le|A||B|$, with equality attained
-- statement:
--   The sumset bound $|A+B|\le|A|\,|B|$ is tight. This concerns the union bound in Lemma 4.1 (p.10) and the bound $|C^\star|\le|R|\cdot|B|$ (p.10).
--
--   For finite sets of integers $A,B$ write $A+B=\{a+b:\ a\in A,\ b\in B\}$. Then:
--
--   1. for all finite $A,B\subseteq\mathbb Z$,
--   $$|A+B|\le|A|\,|B|;$$
--   2. for every $n\ge0$ there are $A,B\subseteq\mathbb Z$ with $|A|=|B|=n$ and $|A+B|=n^2$. For example, take $A=\{0,1,\dots,n-1\}$ and $B=\{0,n,2n,\dots,(n-1)n\}$, whose sums are the base-$n$ representations of $0,\dots,n^2-1$.
--
--   The proof of Lemma 4.1 finishes with a union bound over the at most $n^2$ values in $A+B$, and Section 4.1 uses $|C^\star|=|R+B|\le|R|\,|B|\le3n^{2-\delta}$. Part 2 shows that these counts are attained in general. So the number of potential targets cannot be reduced below $n^2$ without further assumptions on $A$ and $B$.
--
--   **Formalization Note** The sumset is written as the image of $A\times B$ under $(a,b)\mapsto a+b$, to avoid pointwise-set notation.
-- source:
--   Recovery Beats Storage: Improved Space for Preprocessed 3SUM, Section 4.1, proof of Lemma 4.1 ('A union bound over the at most n^2 values in A+B completes the proof') and 'By construction, |C*| <= |R| * |B| <= 3n^{2-delta}', p.10; sharpness

import Mathlib

namespace RecoveryStorage3SUM.Tradeoff

/-- The union bound "over the at most `n²` values in `A + B`" in the proof of Lemma 4.1, p.10, is
tight: `|A + B| ≤ |A| |B|` for all finite `A, B ⊆ ℤ`, and for every `n` there are `n`-element sets
with `|A + B| = n²` (e.g. `A = {0, …, n-1}`, `B = {0, n, …, (n-1)n}`). Here `A + B` is written as
the image of `A × B` under `(a, b) ↦ a + b`. -/
theorem sumset_size_sharp :
    (∀ A B : Finset ℤ, ((A ×ˢ B).image (fun x => x.1 + x.2)).card ≤ A.card * B.card) ∧
      ∀ n : ℕ, ∃ A B : Finset ℤ, A.card = n ∧ B.card = n ∧
        ((A ×ˢ B).image (fun x => x.1 + x.2)).card = n ^ 2 := by sorry

end RecoveryStorage3SUM.Tradeoff
