-- Prove2me | Theorems.hex_a9.hex_0b.Thm_FullHolant_Supplement_lemma_F_6_9_basis_invariants
-- name    : FullHolant.Supplement.lemma_F_6_9_basis_invariants
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T10:05:27.122629+00:00
-- url     : https://prove2.me/theorems/a90b6369-4d7a-5d4d-8ff5-5afee2729d0c
-- title:
--   Lemma F.6.9 (matrix invariants) — $A^{\mathsf T}XA = \mu X$ is preserved by $GO(X)$ steps, pulls back through $W = A^{-1}V$, and conjugation by $[A_{i+1}] = [D_iA_i]$ cancels
-- statement:
--   Let $X = \begin{pmatrix}0&1\\1&0\end{pmatrix}$ and let all matrices be $2 \times 2$ over $\mathbb C$.
--
--   1. **Normalization preserves the edge invariant.** If $D^{\mathsf T}XD = \lambda X$ (i.e. $D \in GO(X)$) and $A^{\mathsf T}XA = \mu X$, then
--   $$(DA)^{\mathsf T}X(DA) = \lambda\mu\, X.$$
--   2. **Pulling back the edge condition.** If $A$ is invertible, $\mu \neq 0$ and $A^{\mathsf T}XA = \mu X$, then $(A^{-1})^{\mathsf T}XA^{-1} = \mu^{-1}X$, and for every $V$,
--   $$(A^{-1}V)^{\mathsf T}X(A^{-1}V) = \mu^{-1}\,V^{\mathsf T}XV.$$
--   3. **Conjugation cancels.** For invertible $D, A$ and any $T$,
--   $$(DA)^{-1}(DTD^{-1})(DA) = A^{-1}TA.$$
--
--   Item 1 is the inductive step for the invariant $A_i^{\mathsf T}XA_i = \mu_iX$ in (F.14). Item 2 shows that the edge condition $V^{\mathsf T}XV \in \mathcal C$ for $F_i$ transfers to $W = A_i^{-1}V$ for $F_0$ whenever $\mathcal C$ is closed under nonzero scalars. Item 3 shows that a global normalization leaves $G_i = [A_i]^{-1}G(F_i)[A_i]$ unchanged.
--
--   **Formalization Note.** Invertibility is `IsUnit A.det`, and `A⁻¹` is the nonsingular inverse.
-- source:
--   Liu–Meng–Wang, A Full Complexity Dichotomy for Complex-Valued Boolean Holant Problems, arXiv:2610.00081, Lemma F.6.9 and its proof ('A global normalization: choose D_i ∈ GO(X), and set A_{i+1} = D_iA_i ... A_i^T X A_i = µ_i X ... if one matrix V satisfies the K-coordinate conditions of Definition F.3.2 for F_i and C ... then W = A_i^{-1}V satisfies the same C-conditions for F_0 ... A normalization conjugates the complete transfer group by [D_i], which cancels when the group is expressed in the original basis using [A_{i+1}] = [D_iA_i]'), pp.F-33–F-34 (PDF pp.51–52).

import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Notation

open Matrix

namespace FullHolant.Supplement

theorem lemma_F_6_9_basis_invariants :
    (∀ (D A : Matrix (Fin 2) (Fin 2) ℂ) (l μ : ℂ),
      Dᵀ * !![(0 : ℂ), 1; 1, 0] * D = l • !![(0 : ℂ), 1; 1, 0] →
      Aᵀ * !![(0 : ℂ), 1; 1, 0] * A = μ • !![(0 : ℂ), 1; 1, 0] →
      (D * A)ᵀ * !![(0 : ℂ), 1; 1, 0] * (D * A) = (l * μ) • !![(0 : ℂ), 1; 1, 0]) ∧
    (∀ (A V : Matrix (Fin 2) (Fin 2) ℂ) (μ : ℂ), IsUnit A.det → μ ≠ 0 →
      Aᵀ * !![(0 : ℂ), 1; 1, 0] * A = μ • !![(0 : ℂ), 1; 1, 0] →
      (A⁻¹)ᵀ * !![(0 : ℂ), 1; 1, 0] * A⁻¹ = μ⁻¹ • !![(0 : ℂ), 1; 1, 0] ∧
      (A⁻¹ * V)ᵀ * !![(0 : ℂ), 1; 1, 0] * (A⁻¹ * V) =
        μ⁻¹ • (Vᵀ * !![(0 : ℂ), 1; 1, 0] * V)) ∧
    (∀ (D A T : Matrix (Fin 2) (Fin 2) ℂ), IsUnit D.det → IsUnit A.det →
      (D * A)⁻¹ * (D * T * D⁻¹) * (D * A) = A⁻¹ * T * A) := by sorry

end FullHolant.Supplement
