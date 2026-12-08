-- Prove2me | Theorems.hex_c8.hex_a0.Thm_JencovaRuskai_theorem_16
-- name    : JencovaRuskai.theorem_16
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:09:49.631722+00:00
-- url     : https://prove2.me/theorems/c8a0ae65-504a-5c64-846a-826598861278
-- title:
--   Theorem 16: convexity of $\hat\Psi_{(p,1)}$ and three equivalent equality conditions
-- statement:
--   Let $\mathcal H_1=\mathbb C^{d_1}$, $\mathcal H_2=\mathbb C^{d_2}$.
--   (1) For $p\in(0,2)$, $\hat\Psi_{(p,1)}$ is convex on positive semidefinite $A_{12}$.
--   (2) For $p\in(0,2)$, positive semidefinite $A_j$ ($j=1,\dots,m$) on $\mathcal H_1\otimes\mathcal H_2$, $A=\sum_jA_j$, and $X_{123}$ the block diagonal matrix of Eq. (61) with blocks $(I_1\otimes W_\nu)X(I_1\otimes W_\nu)^*$ over the $d_2^2$ generalized Pauli operators $W_\nu$ on $\mathcal H_2$ ($\mathcal H_3=\mathbb C^{d_2^2}$), the following are equivalent:
--   (i) $J_p(I,A_{123},A_1\otimes I_{23})=\sum_jJ_p(I,(A_{123})_j,(A_1)_j\otimes I_{23})$ with $A_1=\operatorname{Tr}_2A$, $(A_1)_j=\operatorname{Tr}_2A_j$, $(A_{123})_j=(A_j)_{123}$;
--   (ii) there are positive semidefinite $D_j\in M_{d_1}$, $D=\sum_jD_j$, with $\ker D_j=\ker(A_1)_j$, $[A_j,D_j\otimes I]=0$ and $A_j=A(D^{-1}D_j\otimes I)$ ($D^{-1}$ the generalized inverse);
--   (iii) $\hat\Psi_{(p,1)}(A)=\sum_j\hat\Psi_{(p,1)}(A_j)$.
--
--   Differences from the source:
--   - reading: the domain of Ψ̂_(p,1) and of the A_j (unqualified) → positive semidefinite matrices; reason: as in Theorem 15: the paper's > 0 is semidefinite, (i) uses the semidefinite extension of J_p, (ii) prescribes kernels
--   - reading: the second argument A_1 ⊗ I_23 in (i) → as printed, A_1 ⊗ I_23; reason: Tr_3 A_123 = d_2 (A_1 ⊗ I_2), but J_p(I, X, cY) = Σ_j J_p(I, X_j, cY_j) is equivalent to the c = 1 equation for every c > 0 (the c-dependence is linear in the summands), so the printed form is kept
--   - reading: Ψ̂_(1,1) → S(A_1) − S(A_12) + Tr A_12, Eq. (60); reason: the paper's value at p = 1, the limit p → 1 of (58)
--   - encoding: the ordering W_{j+k(d−1)} = X^jZ^k, j, k = 1, …, d → W indexed by (j, k) ∈ Fin d × Fin d, W = X^jZ^k; reason: X^d = Z^d = I, so the same d² operators; the order of blocks does not affect J_p
--   - reading: "positive matrices D_j" ("D_j > 0") with ker D_j prescribed → D_j positive semidefinite; reason: the paper writes > 0 also for positive semidefinite matrices (p. 2, "A, B > 0 positive semi-definite"); a prescribed nonzero kernel excludes definiteness
--   - reading: D^{−1} for a positive semidefinite D → ginv D, the generalized inverse (cfc of x ↦ x⁻¹ with 0⁻¹ = 0); reason: Section 1.2, Eq. (4), p. 4: "with D^{−1} the generalized inverse"
--   - encoding: J_p(I, A, B) for positive semidefinite A, B with ker B ⊆ ker A, extended by continuity with the conventions of Section 1.2 → Jp p 1 A B with B^{1−p}, log B, B^{−1} and A log A computed by cfc, where 0^q = 0 (q ≠ 0), log 0 = 0 and 0⁻¹ = 0; reason: these conventions put every function on the support of B and give 0 log 0 = 0, which is the continuous extension of Section 3.2
--   - encoding: M_d (and H_1, H_2, H_3) of dimension ≥ 1 → Matrix n n ℂ over a nonempty finite index type (`[Nonempty n]`); reason: n ≃ Fin d; the same matrices
--   - encoding: a finite family A_1, …, A_m (m ≥ 1) and sums over j → functions on a nonempty finite index type ι and Finset sums; reason: ι ≃ Fin m; the same families
--   - encoding: H_1 ⊗ H_2 (⊗ H_3), partial traces Tr_1, Tr_2, Tr_3, X ⊗ I → matrices indexed by m × n and m × (n × k), the published WildeQIT.partialTraceLeft / partialTraceRight, ptr3, ptrMid, Kronecker ⊗ₖ; reason: a fixed basis convention; the subscripts name the remaining systems exactly as in the paper
--   - encoding: traces of products such as Tr K*A^pKB^{1−p}, Tr KK*A log A (real numbers) → the real part of Matrix.trace; reason: on the stated domain these traces are real, so taking the real part changes no value
-- source:
--   Jenčová, Ruskai, A Unified Treatment of Convexity of Relative Entropy and Related Trace Functions, with Conditions for Equality, arXiv:0903.2895v4, Theorem 16, p. 20

import Mathlib
import Definitions.hex_67.hex_19.Def_WildeQIT_partialTrace
import Definitions.hex_e3.hex_1b.Def_JencovaRuskai_MatrixCalculus
import Definitions.hex_12.hex_66.Def_JencovaRuskai_Jp
import Definitions.hex_05.hex_2f.Def_JencovaRuskai_PartialTrace
import Definitions.hex_97.hex_18.Def_JencovaRuskai_Pauli
import Definitions.hex_e8.hex_ca.Def_JencovaRuskai_CarlenLieb

set_option autoImplicit false

open Matrix
open scoped ComplexOrder Kronecker

namespace JencovaRuskai

/-- arXiv:0903.2895v4, Theorem 16, p. 20 (PDF 45). Let `H_1 = ℂ^m`, `H_2 = ℂ^d`.
(1) For `p ∈ (0, 2)`, `Ψ̂_(p,1)` is convex on positive semidefinite `A_12`.
(2) For `p ∈ (0, 2)`, positive semidefinite `A_j` on `H_1 ⊗ H_2`, `A = Σ_j A_j`, and `X_123` the
block diagonal matrix of Eq. (61) with blocks `(I_1 ⊗ W_ν) X (I_1 ⊗ W_ν)*` over the `d²`
generalized Pauli operators `W_ν` on `H_2` (third factor `ℂ^{d²}`), the following are equivalent:
(i) `J_p(I, A_123, A_1 ⊗ I_23) = Σ_j J_p(I, (A_123)_j, (A_1)_j ⊗ I_23)` with `A_1 = Tr_2 A`,
`(A_1)_j = Tr_2 A_j`, `(A_123)_j = (A_j)_123`;
(ii) there are `D_j ∈ M_{d_1}^+`, `D = Σ_j D_j`, with `ker D_j = ker (A_1)_j`, `[A_j, D_j ⊗ I] = 0`
and `A_j = A (D⁻¹ D_j ⊗ I)` (generalized inverse);
(iii) `Ψ̂_(p,1)(A) = Σ_j Ψ̂_(p,1)(A_j)`. -/
theorem theorem_16 {m ι : Type} [Fintype m] [DecidableEq m] [Nonempty m] [Fintype ι] [Nonempty ι] (d : ℕ) [NeZero d] :
    (∀ p ∈ Set.Ioo (0 : ℝ) 2,
      ConvexOn ℝ {A : Matrix (m × Fin d) (m × Fin d) ℂ | A.PosSemidef} (psiHat p)) ∧
    (∀ p ∈ Set.Ioo (0 : ℝ) 2, ∀ A : ι → Matrix (m × Fin d) (m × Fin d) ℂ,
      (∀ j, (A j).PosSemidef) →
      List.TFAE
        [Jp p 1 (blockPauli (∑ j, A j))
              (WildeQIT.partialTraceRight (∑ j, A j) ⊗ₖ (1 : Matrix (Fin d × (Fin d × Fin d)) (Fin d × (Fin d × Fin d)) ℂ)) =
            ∑ j, Jp p 1 (blockPauli (A j))
              (WildeQIT.partialTraceRight (A j) ⊗ₖ (1 : Matrix (Fin d × (Fin d × Fin d)) (Fin d × (Fin d × Fin d)) ℂ)),
         ∃ D : ι → Matrix m m ℂ, (∀ j, (D j).PosSemidef) ∧
           (∀ j, LinearMap.ker (Matrix.toLin' (D j)) = LinearMap.ker (Matrix.toLin' (WildeQIT.partialTraceRight (A j)))) ∧
           (∀ j, A j * (D j ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) =
             (D j ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) * A j) ∧
           (∀ j, A j = (∑ i, A i) * ((ginv (∑ i, D i) * D j) ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ))),
         psiHat p (∑ j, A j) = ∑ j, psiHat p (A j)]) := by sorry

end JencovaRuskai
