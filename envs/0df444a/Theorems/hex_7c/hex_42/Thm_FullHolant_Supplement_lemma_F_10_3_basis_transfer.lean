-- Prove2me | Theorems.hex_7c.hex_42.Thm_FullHolant_Supplement_lemma_F_10_3_basis_transfer
-- name    : FullHolant.Supplement.lemma_F_10_3_basis_transfer
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T10:58:36.004745+00:00
-- url     : https://prove2.me/theorems/7c4266cf-abeb-58d9-bf10-3a3a5863106b
-- title:
--   Theorem F.10.3 / F.1.1 — with $M=KW$ and $K^{\mathsf T}K=X$: $M^{\mathsf T}M=W^{\mathsf T}XW$, $M$ is invertible, and $K(K^{-1}F)=F$
-- statement:
--   Let $K, W, X$ be complex $2 \times 2$ matrices.
--
--   1. **Edge transfer.** If $K^{\mathsf T}K = X$ and $M = KW$, then
--   $$M^{\mathsf T}M = W^{\mathsf T} X W .$$
--   2. **Invertibility.** If $K$ and $W$ are invertible, so is $M = KW$.
--   3. **Returning to ordinary coordinates.** If $K$ is invertible, then for every $2 \times n$ matrix $F$ (for instance, a signature written with one variable as the row index),
--   $$K\,(K^{-1}F) = F .$$
--
--   In Theorem F.10.3, a transformability witness $W$ found in $K$-coordinates corresponds to the ordinary-coordinate basis $M = KW$. Item 1 shows that $M$ transforms the binary equality edge exactly as $W$ transforms the $K$-coordinate edge $X$. Together with $M^{-1}(KF) = W^{-1}F$, this shows that one basis handles both the edge and the signature set. Item 3 is the identity $K\hat{\mathcal F} = \mathcal F$ for $\hat{\mathcal F} = K^{-1}\mathcal F$ used in the proof of Theorem F.1.1, which identifies $\mathrm{Tract}(K\hat{\mathcal F})$ with $\mathrm{Tract}(\mathcal F)$.
--
--   **Formalization Note.** Matrices are over $\mathbb C$. Invertibility is stated as a unit determinant, and $K^{-1}$ is Mathlib's nonsingular inverse. The action on a signature is shown on one variable; the tensor-power action is the same identity applied variable by variable.
-- source:
--   Liu–Meng–Wang, A Full Complexity Dichotomy for Complex-Valued Boolean Holant Problems, arXiv:2610.00081, end of the proof of Theorem F.10.3 ('if W satisfies the transformability conditions in K-coordinates, the ordinary-coordinate basis matrix is M = KW. Since K^T K = X, M^{-1}(KF) = W^{-1}F, M^T M = W^T X W, so one basis handles both the edge and the entire signature set') and proof of Theorem F.1.1 ('put F̂ = K^{-1}F ... Since KF̂ = F'), p.F-70 (PDF p.88).

import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

namespace FullHolant.Supplement

theorem lemma_F_10_3_basis_transfer :
    (∀ K W X : Matrix (Fin 2) (Fin 2) ℂ, K.transpose * K = X →
      (K * W).transpose * (K * W) = W.transpose * X * W) ∧
    (∀ K W : Matrix (Fin 2) (Fin 2) ℂ, IsUnit K.det → IsUnit W.det →
      IsUnit (K * W).det) ∧
    (∀ (n : ℕ) (K : Matrix (Fin 2) (Fin 2) ℂ) (F : Matrix (Fin 2) (Fin n) ℂ), IsUnit K.det →
      K * (K⁻¹ * F) = F) := by sorry

end FullHolant.Supplement
