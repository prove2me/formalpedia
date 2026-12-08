-- Prove2me | Theorems.hex_6f.hex_c6.Thm_JencovaRuskai_theorem_15
-- name    : JencovaRuskai.theorem_15
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:10:02.714047+00:00
-- url     : https://prove2.me/theorems/6fc691d6-4b50-5940-99e4-910e8899af2b
-- title:
--   Theorem 15: convexity of $\hat\Phi_{(p,1)}$ and three equivalent equality conditions
-- statement:
--   Blocks are $d_1\times d_1$ matrices indexed by $k$ in a finite set of size $d_2$; a tuple $(A_k)_k$ is the block diagonal $\oplus_kA_k$ on $\mathbb C^{d_1}\otimes\mathbb C^{d_2}$, with $\operatorname{Tr}_2\oplus_kA_k=\sum_kA_k$.
--   (1) For $p\in(0,2)$, $\hat\Phi_{(p,1)}$ is convex on tuples of positive semidefinite matrices.
--   (2) For $p\in(0,2)$, positive semidefinite $A_{jk}$ ($j=1,\dots,m$), $A_j=\oplus_kA_{jk}$, $A_k=\sum_jA_{jk}$, $A=\sum_jA_j=\oplus_kA_k$, the following are equivalent:
--   (i) $J_p(I,A,(\operatorname{Tr}_2A)\otimes I_2)=\sum_jJ_p(I,A_j,(\operatorname{Tr}_2A_j)\otimes I_2)$;
--   (ii) there are positive semidefinite $D_j$, $D=\sum_jD_j$, with $[A_{jk},D_j]=0$, $\ker D_j=\ker(\sum_kA_{jk})$ and $A_{jk}=A_kD^{-1}D_j$ ($D^{-1}$ the generalized inverse);
--   (iii) $\hat\Phi_{(p,1)}(A_1,A_2,\dots)=\sum_j\hat\Phi_{(p,1)}(A_{j1},A_{j2},\dots)$.
--
--   Differences from the source:
--   - reading: "positive matrices D_j" ("D_j > 0") with ker D_j prescribed → D_j positive semidefinite; reason: the paper writes > 0 also for positive semidefinite matrices (p. 2, "A, B > 0 positive semi-definite"); a prescribed nonzero kernel excludes definiteness
--   - reading: D^{−1} for a positive semidefinite D → ginv D, the generalized inverse (cfc of x ↦ x⁻¹ with 0⁻¹ = 0); reason: Section 1.2, Eq. (4), p. 4: "with D^{−1} the generalized inverse"
--   - reading: the domain of Φ̂_(p,1) and of the A_jk (unqualified; Section 4 uses A > 0 in the paper's semidefinite sense) → tuples of positive semidefinite matrices; reason: the paper writes > 0 for positive semidefinite matrices (p. 2), (i) uses the semidefinite extension of J_p and (ii) prescribes kernels; the closed forms (56), (59) are defined and continuous there
--   - reading: Φ̂_(p,1)(A) := Υ̂_{p,1}(K, A) with K = (1/d) I ⊗ |1⟩⟨e_1| (Eq. (53)) → the closed forms (56) for p ≠ 1 and (59) for p = 1; reason: the printed factor 1/d contradicts the displayed matrix of (53) and the identity K*A^pK = (Σ_k A_k^p) ⊗ |e_1⟩⟨e_1| used to derive (55)-(56)
--   - encoding: J_p(I, A, B) for positive semidefinite A, B with ker B ⊆ ker A, extended by continuity with the conventions of Section 1.2 → Jp p 1 A B with B^{1−p}, log B, B^{−1} and A log A computed by cfc, where 0^q = 0 (q ≠ 0), log 0 = 0 and 0⁻¹ = 0; reason: these conventions put every function on the support of B and give 0 log 0 = 0, which is the continuous extension of Section 3.2
--   - encoding: M_d (and H_1, H_2, H_3) of dimension ≥ 1 → Matrix n n ℂ over a nonempty finite index type (`[Nonempty n]`); reason: n ≃ Fin d; the same matrices
--   - encoding: a finite family A_1, …, A_m (m ≥ 1) and sums over j → functions on a nonempty finite index type ι and Finset sums; reason: ι ≃ Fin m; the same families
--   - encoding: traces of products such as Tr K*A^pKB^{1−p}, Tr KK*A log A (real numbers) → the real part of Matrix.trace; reason: on the stated domain these traces are real, so taking the real part changes no value
-- source:
--   Jenčová, Ruskai, A Unified Treatment of Convexity of Relative Entropy and Related Trace Functions, with Conditions for Equality, arXiv:0903.2895v4, Theorem 15, p. 19

import Mathlib
import Definitions.hex_e3.hex_1b.Def_JencovaRuskai_MatrixCalculus
import Definitions.hex_12.hex_66.Def_JencovaRuskai_Jp
import Definitions.hex_e8.hex_ca.Def_JencovaRuskai_CarlenLieb

set_option autoImplicit false

open Matrix
open scoped ComplexOrder Kronecker

namespace JencovaRuskai

/-- arXiv:0903.2895v4, Theorem 15, p. 19 (PDF 44). Blocks are indexed by `k ∈ κ` (the paper's
`d_2` blocks of size `d_1`); a tuple `A = (A_k)_k` of positive semidefinite `d_1 × d_1` matrices is
the block diagonal `⊕_k A_k` on `ℂ^{d_1} ⊗ ℂ^κ`, with `Tr_2 ⊕_k A_k = Σ_k A_k`.
(1) For `p ∈ (0, 2)`, `Φ̂_(p,1)` is convex on tuples of positive semidefinite matrices.
(2) For `p ∈ (0, 2)` and positive semidefinite `A_jk`, `A_k = Σ_j A_jk`, `A_j = ⊕_k A_jk`,
`A = Σ_j A_j`, the following are equivalent:
(i) `J_p(I, A, (Tr_2 A) ⊗ I_2) = Σ_j J_p(I, A_j, (Tr_2 A_j) ⊗ I_2)`;
(ii) there are positive semidefinite `D_j`, `D = Σ_j D_j`, with `[A_jk, D_j] = 0`,
`ker D_j = ker(Σ_k A_jk)` and `A_jk = A_k D⁻¹ D_j` (generalized inverse);
(iii) `Φ̂_(p,1)(A_1, A_2, …) = Σ_j Φ̂_(p,1)(A_j1, A_j2, …)`. -/
theorem theorem_15 {m κ ι : Type} [Fintype m] [DecidableEq m] [Nonempty m] [Fintype κ] [DecidableEq κ] [Nonempty κ]
    [Fintype ι] [Nonempty ι] :
    (∀ p ∈ Set.Ioo (0 : ℝ) 2,
      ConvexOn ℝ {A : κ → Matrix m m ℂ | ∀ k, (A k).PosSemidef} (phiHat p)) ∧
    (∀ p ∈ Set.Ioo (0 : ℝ) 2, ∀ A : ι → κ → Matrix m m ℂ, (∀ j k, (A j k).PosSemidef) →
      List.TFAE
        [Jp p 1 (blockDiag (∑ j, A j)) ((∑ k, ∑ j, A j k) ⊗ₖ (1 : Matrix κ κ ℂ)) =
            ∑ j, Jp p 1 (blockDiag (A j)) ((∑ k, A j k) ⊗ₖ (1 : Matrix κ κ ℂ)),
         ∃ D : ι → Matrix m m ℂ, (∀ j, (D j).PosSemidef) ∧
           (∀ j k, A j k * D j = D j * A j k) ∧
           (∀ j, LinearMap.ker (Matrix.toLin' (D j)) =
             LinearMap.ker (Matrix.toLin' (∑ k, A j k))) ∧
           (∀ j k, A j k = (∑ i, A i k) * ginv (∑ i, D i) * D j),
         phiHat p (∑ j, A j) = ∑ j, phiHat p (A j)]) := by sorry

end JencovaRuskai
