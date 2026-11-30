-- Prove2me | Theorems.hex_ad.hex_5b.Thm_FoundationsML_MultiClass_ecoc_hamming_decoding_bound_zero_entries
-- name    : FoundationsML.MultiClass.ecoc_hamming_decoding_bound_zero_entries
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T09:05:46.668206+00:00
-- url     : https://prove2.me/theorems/ad5ba37e-af4e-43c5-adca-750eca3d07bd
-- title:
--   ECOC Hamming decoding: training error $\le \frac c\rho(q+2(1-q)\varepsilon)$
-- statement:
--   This is the Hamming-decoding training-error bound with the contribution of zero code entries made explicit.
--
--   Let $M\in\{-1,0,+1\}^{\mathcal Y\times c}$ be a coding matrix with $c\ge1$ columns, and let $\rho>0$ lower-bound the distance $\Delta(M(r),M(r'))=\sum_s\frac{1-M(r,s)M(r',s)}2$ between distinct rows. Let $f_1,\dots,f_c$ be real-valued hypotheses and $h$ a Hamming decoder. Let $(x_1,y_1),\dots,(x_m,y_m)$ be a sample with $m\ge1$. Let $T=\{(i,s):M(y_i,s)=0\}$ be the set of ignored example–column pairs, $q=|T|/(mc)$ their fraction, and
--   $$
--   \varepsilon=\frac1{|T^c|}\sum_{(i,s)\in T^c}\mathbf 1\bigl[M(y_i,s)\neq\mathrm{sign}(f_s(x_i))\bigr]
--   $$
--   the binary misclassification rate on the non-ignored pairs. Then
--   $$
--   \frac1m\bigl|\{i:h(x_i)\neq y_i\}\bigr|\le\frac c\rho\bigl(q+2(1-q)\varepsilon\bigr),
--   $$
--   where $(1-q)\varepsilon=\frac1{mc}\sum_{(i,s)\in T^c}\mathbf 1[M(y_i,s)\neq\mathrm{sign}(f_s(x_i))]$.
--
--   This is the consequence of the first part of Corollary 2 stated by Allwein, Schapire and Singer. It bounds the multiclass training error of Hamming decoding by the error rates of the binary classifiers, together with the trade-off between the row distance $\rho$ and the fraction $q$ of zero entries.
-- source:
--   Allwein, Schapire, Singer (2000), Reducing Multiclass to Binary: A Unifying Approach for Margin Classifiers, JMLR 1:113-141, https://www.jmlr.org/papers/volume1/allwein00a/allwein00a.pdf, Section 4, discussion after Corollary 2 ("the training error using Hamming decoding is bounded above by (ell/rho)(q + 2(1-q) epsilon)"), p. 124; cited in Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning (2nd ed.), Section 9.6, p. 236

import Mathlib

namespace FoundationsML.MultiClass

theorem ecoc_hamming_decoding_bound_zero_entries {X Y : Type*} [DecidableEq Y] {m c : ℕ} (hm : 0 < m) (hc : 0 < c)
    (M : Y → Fin c → ℝ) (hM : ∀ r s, M r s = -1 ∨ M r s = 0 ∨ M r s = 1)
    (ρ : ℝ) (hρpos : 0 < ρ) (hρ : ∀ r r', r ≠ r' → ρ ≤ ∑ s, (1 - M r s * M r' s) / 2)
    (f : Fin c → X → ℝ) (h : X → Y)
    (hdec : ∀ x l, ∑ s, (1 - Real.sign (M (h x) s * f s x)) / 2 ≤
      ∑ s, (1 - Real.sign (M l s * f s x)) / 2)
    (x : Fin m → X) (y : Fin m → Y) :
    ((Finset.univ.filter fun i => h (x i) ≠ y i).card : ℝ) / m ≤
      ((c : ℝ) / ρ) * ((1 / ((m : ℝ) * c)) *
          ∑ i, ∑ s, (if M (y i) s = 0 then (1 : ℝ) else 0) +
        2 * ((1 / ((m : ℝ) * c)) *
          ∑ i, ∑ s, (if M (y i) s = 0 then (0 : ℝ) else
            if M (y i) s ≠ Real.sign (f s (x i)) then 1 else 0))) := by sorry

end FoundationsML.MultiClass
