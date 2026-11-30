-- Prove2me | Theorems.hex_7b.hex_f0.Thm_FoundationsML_MultiClass_ecoc_voting_margin_eq_hamming_gap
-- name    : FoundationsML.MultiClass.ecoc_voting_margin_eq_hamming_gap
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T17:18:21.957774+00:00
-- url     : https://prove2.me/theorems/7bf0a1f2-0ff7-4f66-890a-8cece2a120ff
-- title:
--   ECOC as a voting method: margin $=(\min_{\ell\ne y}d(\ell)-d(y))/T$
-- statement:
--   This makes precise the remark in Schapire, Freund, Bartlett and Lee, *Boosting the margin: a new explanation for the effectiveness of voting methods*, Annals of Statistics 26(5), 1998, Section 4 (p. 16): "The ECOC combination rule can also be viewed as a voting method … Since ECOC is a voting method, we can measure margins just as we do for boosting and bagging."
--
--   **Setting.**
--
--   1. $Y$ is a finite label set with at least two labels.
--   2. $M$ is an error-correcting output code assigning each label $\ell$ a codeword $M(\ell,1),\dots,M(\ell,T)$, with $T\ge1$.
--   3. $b=(b_1,\dots,b_T)$ is the vector of bits predicted by the base classifiers on an instance $x$, that is, $b_t=h_t(x)$.
--
--   Each base classifier casts one vote for every label $\ell$ with $M(\ell,t)=b_t$. The normalized vote is
--   $$
--   g(\ell)=\frac1T\sum_{t=1}^T\mathbf 1[M(\ell,t)=b_t],
--   $$
--   a convex combination of $\{0,1\}$-valued base classifiers, as in Appendix A. The margin of the labeled example $(x,y)$ is $g(y)-\max_{\ell\ne y}g(\ell)$. Write $d(\ell)=\#\{t:M(\ell,t)\ne b_t\}$ for the Hamming distance between the codeword of $\ell$ and $b$.
--
--   **Statement.**
--
--   1. The voting margin equals the normalized Hamming-distance gap:
--   $$
--   g(y)-\max_{\ell\ne y}g(\ell)=\frac{\min_{\ell\ne y}d(\ell)-d(y)}{T}.
--   $$
--   2. The margin is positive if and only if $d(y)<d(\ell)$ for every $\ell\ne y$, that is, if and only if Hamming decoding returns $y$ as the unique closest codeword.
--
--   Thus the label receiving the most votes is the Hamming-decoded label. The margin bounds for voting classifiers (Appendix A, Theorem 6) therefore apply to ECOC with the margin measured by the Hamming-distance gap.
--
--   **Formalization Note.** Codewords and predictions are integer vectors; the identity does not use the restriction to $\pm1$ entries. The maximum and minimum over $\ell\ne y$ are `Finset.sup'` and `Finset.inf'` over `univ.erase y`.
-- source:
--   Schapire, Freund, Bartlett, Lee, Boosting the margin: a new explanation for the effectiveness of voting methods, Annals of Statistics 26(5):1651-1686, 1998 (https://projecteuclid.org/euclid.aos/1024691352), Section 4, p. 16 (ECOC combination rule viewed as a voting method), with the margin of Appendix A, Eq. (13)

import Mathlib

namespace FoundationsML.MultiClass

open Finset in
theorem ecoc_voting_margin_eq_hamming_gap {L : Type*} [Fintype L] [DecidableEq L] [Nontrivial L] (T : ℕ) (hT : 0 < T)
    (M : L → Fin T → ℤ) (b : Fin T → ℤ) (y : L) :
    let g : L → ℝ := fun l => (1 / (T : ℝ)) * ∑ t, (if M l t = b t then (1 : ℝ) else 0)
    let dist : L → ℝ := fun l => ((univ.filter fun t => M l t ≠ b t).card : ℝ)
    (g y - (univ.erase y).sup' univ_nontrivial.erase_nonempty g =
        ((univ.erase y).inf' univ_nontrivial.erase_nonempty dist - dist y) / T) ∧
      (0 < g y - (univ.erase y).sup' univ_nontrivial.erase_nonempty g ↔
        ∀ l, l ≠ y → dist y < dist l) := by sorry

end FoundationsML.MultiClass
