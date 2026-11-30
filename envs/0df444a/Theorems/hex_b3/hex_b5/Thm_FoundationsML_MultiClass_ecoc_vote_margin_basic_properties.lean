-- Prove2me | Theorems.hex_b3.hex_b5.Thm_FoundationsML_MultiClass_ecoc_vote_margin_basic_properties
-- name    : FoundationsML.MultiClass.ecoc_vote_margin_basic_properties
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T09:51:05.288581+00:00
-- url     : https://prove2.me/theorems/b3b5c46d-7aae-476a-9ac2-a6c6c030ac65
-- title:
--   Votes $\nu(f,\eta,x,r)$: decoding = argmax, range $[-1,1]$, margin $>0$ iff correct
-- statement:
--   These are the basic properties of the normalized vote $\nu$ and of the margin used in the generalization analysis of AdaBoost with loss-based decoding (Allwein, Schapire and Singer 2000, Section 5, p. 126).
--
--   **Setting.**
--   1. $\mathcal Y$ is a finite label set with at least two labels.
--   2. $M:\mathcal Y\times\{1,\dots,\ell\}\to\mathbb R$ is a coding matrix with $\ell\ge1$ columns.
--   3. $f(x,\cdot)\in\mathbb R^\ell$ is the vector of predictions on an instance $x$, and $\eta>0$.
--
--   The exponential-loss decoding distance and the vote are
--   $$d(r)=\sum_{s=1}^{\ell}e^{-\eta M(r,s)f(x,s)},\qquad \nu(f,\eta,x,r)=-\frac1\eta\ln\Big(\frac{d(r)}{\ell}\Big).$$
--   The margin of $(x,y)$ is
--   $$M_{f,\eta}(x,y)=\tfrac12\big(\nu(f,\eta,x,y)-\max_{r\ne y}\nu(f,\eta,x,r)\big).$$
--
--   **Statement.**
--   1. *Loss-based decoding is vote maximization (Eq. (18)).* For all labels $r,r'$, $d(r)\le d(r')$ if and only if $\nu(f,\eta,x,r')\le\nu(f,\eta,x,r)$. Hence $\arg\min_r d(r)=\arg\max_r\nu(f,\eta,x,r)$.
--   2. *Normalization.* If $|M(r,s)|\le1$ and $|f(x,s)|\le1$ for all $r,s$ (for example $M\in\{-1,0,+1\}^{k\times\ell}$ and $f\in\mathrm{co}(\mathcal H)$), then $\nu(f,\eta,x,r)\in[-1,1]$ for every $r$.
--   3. *Positive margin means correct classification.* $M_{f,\eta}(x,y)>0$ if and only if $d(y)<d(r)$ for every $r\neq y$. In other words, loss-based decoding outputs the correct label $y$, with no ties.
--
--   These facts justify the paper's definition of the margin. Rewriting the decoding rule as a vote keeps the classifier $H$ unchanged, places the votes in $[-1,1]$, and makes the sign of the margin record whether $H$ classifies correctly.
--
--   **Formalization Note.** $d$ is written out as the sum of exponentials of $-(\eta\,M(r,s)f(x,s))$, the maximum over $r\neq y$ is a `Finset.sup'` over `Finset.univ.erase y`, and the instance $x$ is fixed.
-- source:
--   Allwein, Schapire, Singer 2000, Reducing Multiclass to Binary: A Unifying Approach for Margin Classifiers, JMLR 1:113-141, https://www.jmlr.org/papers/volume1/allwein00a/allwein00a.pdf, Section 5, p. 126 (Eqs. (15)-(18) and the margin definition: 'it is always in the range [-1,+1]', 'the margin is positive if and only if H correctly classifies example (x,y)')

import Mathlib

namespace FoundationsML.MultiClass

theorem ecoc_vote_margin_basic_properties {Y : Type*} [Fintype Y] [DecidableEq Y] [Nontrivial Y] (ℓ : ℕ) (hℓ : 0 < ℓ)
    (M : Y → Fin ℓ → ℝ) (f : Fin ℓ → ℝ) (η : ℝ) (hη : 0 < η) :
    (∀ r r' : Y,
      ∑ s, Real.exp (-(η * (M r s * f s))) ≤ ∑ s, Real.exp (-(η * (M r' s * f s))) ↔
      -(1 / η) * Real.log ((1 / (ℓ : ℝ)) * ∑ s, Real.exp (-(η * (M r' s * f s)))) ≤
        -(1 / η) * Real.log ((1 / (ℓ : ℝ)) * ∑ s, Real.exp (-(η * (M r s * f s))))) ∧
    ((∀ r s, |M r s| ≤ 1) → (∀ s, |f s| ≤ 1) → ∀ r : Y,
      -(1 / η) * Real.log ((1 / (ℓ : ℝ)) * ∑ s, Real.exp (-(η * (M r s * f s)))) ∈
        Set.Icc (-1 : ℝ) 1) ∧
    (∀ y : Y, 0 < (1 / 2) *
        (-(1 / η) * Real.log ((1 / (ℓ : ℝ)) * ∑ s, Real.exp (-(η * (M y s * f s)))) -
          (Finset.univ.erase y).sup' Finset.univ_nontrivial.erase_nonempty
            (fun r => -(1 / η) * Real.log ((1 / (ℓ : ℝ)) *
              ∑ s, Real.exp (-(η * (M r s * f s)))))) ↔
      ∀ r ≠ y, ∑ s, Real.exp (-(η * (M y s * f s))) < ∑ s, Real.exp (-(η * (M r s * f s)))) := by sorry

end FoundationsML.MultiClass
