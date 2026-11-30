-- Prove2me | Theorems.hex_da.hex_33.Thm_FoundationsML_MultiClass_ecoc_decoding_figure2_example
-- name    : FoundationsML.MultiClass.ecoc_decoding_figure2_example
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T11:41:33.439644+00:00
-- url     : https://prove2.me/theorems/da332d22-9be2-543d-afcc-32bd76aa7a15
-- title:
--   Hamming vs. loss-based decoding: the example of Figure 2 (Allwein–Schapire–Singer)
-- statement:
--   This is the worked example of Figure 2 in Allwein, Schapire and Singer (2000), p. 121. It shows that Hamming decoding and loss-based decoding can predict different classes.
--
--   **Setting.** There are $k=4$ classes and a code of length $\ell=7$, with coding matrix
--   $$\mathbf M=\begin{pmatrix}-1&0&-1&-1&+1&-1&-1\\+1&-1&0&+1&+1&+1&-1\\+1&0&-1&-1&-1&+1&+1\\-1&-1&+1&0&-1&-1&+1\end{pmatrix}.$$
--   The outputs of the seven binary classifiers on a test point are
--   $$\mathbf f(x)=(0.5,\,-7,\,-1,\,-2,\,-10,\,-12,\,9).$$
--   The two distances are defined in Eqs. (4) and (5):
--   1. Hamming decoding: $d_H(\mathbf M(r),\mathbf f(x))=\sum_s\frac{1-\mathrm{sign}(M(r,s)f_s(x))}2$, with $\mathrm{sign}(0)=0$;
--   2. loss-based decoding with the exponential loss $L(z)=e^{-z}$: $d_L(\mathbf M(r),\mathbf f(x))=\sum_se^{-M(r,s)f_s(x)}$.
--
--   **Statement.**
--   1. The Hamming distances to the four rows are $3.5,\ 4.5,\ 1.5,\ 2.5$.
--   2. Hence Hamming decoding uniquely predicts class $3$.
--   3. Loss-based decoding uniquely predicts class $4$: the loss distance of row $4$ is strictly smaller than that of every other row.
--
--   The figure reports the loss distances as about $30{,}133$, $192{,}893$, $162{,}757$ and $5.4$. The example shows that loss-based decoding uses the magnitudes of the predictions, which Hamming decoding ignores.
--
--   **Formalization Note.** Classes $1,\dots,4$ are the indices `0,…,3` of `Fin 4`. The sign is `Real.sign`, which is $0$ at $0$, as in Eq. (4).
-- source:
--   Allwein, Schapire, Singer, Reducing Multiclass to Binary: A Unifying Approach for Margin Classifiers, JMLR 1 (2000), https://www.jmlr.org/papers/volume1/allwein00a/allwein00a.pdf, p. 121, Figure 2, with Eqs. (4)-(5) on p. 120

import Mathlib

namespace FoundationsML.MultiClass

theorem ecoc_decoding_figure2_example :
    let M : Fin 4 → Fin 7 → ℝ := ![![-1, 0, -1, -1, 1, -1, -1], ![1, -1, 0, 1, 1, 1, -1],
      ![1, 0, -1, -1, -1, 1, 1], ![-1, -1, 1, 0, -1, -1, 1]]
    let f : Fin 7 → ℝ := ![1 / 2, -7, -1, -2, -10, -12, 9]
    let dH : Fin 4 → ℝ := fun r => ∑ s, (1 - Real.sign (M r s * f s)) / 2
    let dL : Fin 4 → ℝ := fun r => ∑ s, Real.exp (-(M r s * f s))
    (dH 0 = 7 / 2 ∧ dH 1 = 9 / 2 ∧ dH 2 = 3 / 2 ∧ dH 3 = 5 / 2) ∧
      (∀ r, r ≠ 2 → dH 2 < dH r) ∧ (∀ r, r ≠ 3 → dL 3 < dL r) := by sorry

end FoundationsML.MultiClass
