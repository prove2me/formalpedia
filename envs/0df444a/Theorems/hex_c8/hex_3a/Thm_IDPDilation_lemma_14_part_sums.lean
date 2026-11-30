-- Prove2me | Theorems.hex_c8.hex_3a.Thm_IDPDilation_lemma_14_part_sums
-- name    : IDPDilation.lemma_14_part_sums
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T10:30:38.709566+00:00
-- url     : https://prove2.me/theorems/c83a7808-6601-55b7-ba64-bf6cc9e80926
-- title:
--   Lemma 14 of [Lig26]: part sums of the local decomposition solve $[C_i,D_i]$ with right-hand side $|L_j|N b_i$
-- statement:
--   Let $C\in\mathbb Z^{t\times r}$, $D\in\mathbb Z^{t\times s}$, $N\in\mathbb Z_{\ge0}$ and $b\in\mathbb Z^t$. Let $[w^l;y^l]$, $l\in[\ell]$, be integer vectors with
--
--   $$Cw^l+Dy^l=N\,b\qquad(l\in[\ell]),$$
--
--   and let $g:[\ell]\to[k]$ define the partition $L_j=g^{-1}(j)$ of $[\ell]$. Then for every $j\in[k]$,
--
--   $$C\sum_{l\in L_j}w^l+D\sum_{l\in L_j}y^l=|L_j|\,N\,b,$$
--
--   and the parts reassemble the whole family:
--
--   $$\sum_{j\in[k]}\sum_{l\in L_j}w^l=\sum_{l\in[\ell]}w^l,\qquad\sum_{j\in[k]}\sum_{l\in L_j}y^l=\sum_{l\in[\ell]}y^l .$$
--
--   This is the concluding computation of Lemma 14 of [Lig26]. With $|L_j|=N'$ and $M=N'N$, the part sums $[v^j;x^j_i]$ solve the $i$-th local system with right-hand side $Mb_i$, and together they decompose the original solution.
--
--   **Formalization Note** Matrix-vector products are `Matrix.mulVec`; the parts are the fibres `Finset.univ.filter (fun l => g l = j)`.
-- source:
--   K. Ligthart, Value Functions of Separable Convex Integer Programs are Periodically Convex, arXiv 2606.30330, Appendix B, pp. 35, end of the proof of Lemma 14: 'Set v^j = ... and x^j_i = Σ_{l∈L_j} y^l_i ... Since L_j partitions [ℓ], the subsolutions [v^j; x^j_1; ...; x^j_n] for j ∈ [k] describe a decomposition of x, which additionally satisfies C_i v^j + D_i x^j_i = C_i Σ_{l∈L_j} w^l_i + D_i Σ_{l∈L_j} y^l_i = Σ_{l∈L_j} (C_i w^l_i + D_i y^l_i) = Σ_{l∈L_j} N b_i = N'·N b_i = M b_i.'

import Mathlib

namespace IDPDilation

theorem lemma_14_part_sums {t r s ℓ k : ℕ} (C : Matrix (Fin t) (Fin r) ℤ) (D : Matrix (Fin t) (Fin s) ℤ)
    (N : ℕ) (b : Fin t → ℤ) (w : Fin ℓ → Fin r → ℤ) (y : Fin ℓ → Fin s → ℤ)
    (hsol : ∀ l, Matrix.mulVec C (w l) + Matrix.mulVec D (y l) = (N : ℤ) • b) (g : Fin ℓ → Fin k) :
    (∀ j, Matrix.mulVec C (∑ l ∈ Finset.univ.filter (fun l => g l = j), w l) +
        Matrix.mulVec D (∑ l ∈ Finset.univ.filter (fun l => g l = j), y l) =
        (((Finset.univ.filter (fun l => g l = j)).card * N : ℕ) : ℤ) • b) ∧
    (∑ j, ∑ l ∈ Finset.univ.filter (fun l => g l = j), w l) = ∑ l, w l ∧
    (∑ j, ∑ l ∈ Finset.univ.filter (fun l => g l = j), y l) = ∑ l, y l := by sorry

end IDPDilation
