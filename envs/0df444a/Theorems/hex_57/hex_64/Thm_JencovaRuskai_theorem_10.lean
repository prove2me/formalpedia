-- Prove2me | Theorems.hex_57.hex_64.Thm_JencovaRuskai_theorem_10
-- name    : JencovaRuskai.theorem_10
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:09:02.334626+00:00
-- url     : https://prove2.me/theorems/57647b29-4ae5-56d1-821a-f3cbf9bcd0d6
-- title:
--   Theorem 10: equality conditions for $K=I$ and positive semidefinite $A_j,B_j$ — four equivalent forms
-- statement:
--   Let $A_1,\dots,A_m$, $B_1,\dots,B_m$ ($m\ge1$) be positive semidefinite with $\ker B_j\subseteq\ker A_j$, $A=\sum_jA_j$, $B=\sum_jB_j$. The following are equivalent:
--   (a) $J_p(I,A,B)=\sum_jJ_p(I,A_j,B_j)$ for all $p\in(0,2)$;
--   (b) the same for some $p\in(0,2)$;
--   (c) $A_j^{it}B_j^{-it}=A^{it}B^{-it}P_{(\ker B_j)^\perp}$ for all $j$ and $t\in\mathbb R$;
--   (d) there are positive semidefinite $D_1,\dots,D_m$ with $\ker D_j=\ker B_j$, $[A_j,D_j]=[B_j,D_j]=0$ and, with $D=\sum_jD_j$, $A_j=AD^{-1}D_j$, $B_j=BD^{-1}D_j$ (38).
--   $J_p(I,\cdot,\cdot)$ is the extension of Section 3.2; $X^{it}$ acts on the support of $X$ and is $0$ on $\ker X$; $D^{-1}$ is the generalized inverse.
--
--   Differences from the source:
--   - reading: "positive matrices D_j" ("D_j > 0") with ker D_j prescribed → D_j positive semidefinite; reason: the paper writes > 0 also for positive semidefinite matrices (p. 2, "A, B > 0 positive semi-definite"); a prescribed nonzero kernel excludes definiteness
--   - reading: D^{−1} for a positive semidefinite D → ginv D, the generalized inverse (cfc of x ↦ x⁻¹ with 0⁻¹ = 0); reason: Section 1.2, Eq. (4), p. 4: "with D^{−1} the generalized inverse"
--   - reading: A^{it} for a positive semidefinite (possibly singular) A → exp(it log A) on (ker A)⊥ and 0 on ker A, for every t (so A^{i0} is the support projection); reason: the Section 1.2 support convention; with 0^{i0} = 1 clause (c) at t = 0 fails for A_1 = 0, B_1 ≠ 0 with B_1 orthogonal to A, where (a) holds
--   - encoding: J_p(I, A, B) for positive semidefinite A, B with ker B ⊆ ker A, extended by continuity with the conventions of Section 1.2 → Jp p 1 A B with B^{1−p}, log B, B^{−1} and A log A computed by cfc, where 0^q = 0 (q ≠ 0), log 0 = 0 and 0⁻¹ = 0; reason: these conventions put every function on the support of B and give 0 log 0 = 0, which is the continuous extension of Section 3.2
--   - encoding: M_d (and H_1, H_2, H_3) of dimension ≥ 1 → Matrix n n ℂ over a nonempty finite index type (`[Nonempty n]`); reason: n ≃ Fin d; the same matrices
--   - encoding: a finite family A_1, …, A_m (m ≥ 1) and sums over j → functions on a nonempty finite index type ι and Finset sums; reason: ι ≃ Fin m; the same families
--   - encoding: traces of products such as Tr K*A^pKB^{1−p}, Tr KK*A log A (real numbers) → the real part of Matrix.trace; reason: on the stated domain these traces are real, so taking the real part changes no value
-- source:
--   Jenčová, Ruskai, A Unified Treatment of Convexity of Relative Entropy and Related Trace Functions, with Conditions for Equality, arXiv:0903.2895v4, Theorem 10, p. 13

import Mathlib
import Definitions.hex_e3.hex_1b.Def_JencovaRuskai_MatrixCalculus
import Definitions.hex_12.hex_66.Def_JencovaRuskai_Jp

set_option autoImplicit false

open Matrix
open scoped ComplexOrder Kronecker

namespace JencovaRuskai

/-- arXiv:0903.2895v4, Theorem 10, p. 13 (PDF 38): equality conditions for `K = I`. Let
`A_1, …, A_m`, `B_1, …, B_m` be positive semidefinite with `ker B_j ⊆ ker A_j`, `A = Σ_j A_j`,
`B = Σ_j B_j`, and `J_p(I, ·, ·)` the extension of Section 3.2 to such pairs. Equivalent:
(a) `J_p(I, A, B) = Σ_j J_p(I, A_j, B_j)` for all `p ∈ (0, 2)`;
(b) the same for some `p ∈ (0, 2)`;
(c) `A_j^{it} B_j^{−it} = A^{it} B^{−it} P_{(ker B_j)⊥}` for all `j` and `t ∈ ℝ`;
(d) there are positive semidefinite `D_1, …, D_m` with `ker D_j = ker B_j`,
`[A_j, D_j] = [B_j, D_j] = 0` and, with `D = Σ_j D_j`, `A_j = A D⁻¹ D_j`, `B_j = B D⁻¹ D_j` (38).
Imaginary powers act on the support (`0` on the kernel) and `D⁻¹` is the generalized inverse
(Section 1.2). -/
theorem theorem_10 {n ι : Type} [Fintype n] [DecidableEq n] [Nonempty n] [Fintype ι] [Nonempty ι]
    (A B : ι → Matrix n n ℂ) (hA : ∀ j, (A j).PosSemidef) (hB : ∀ j, (B j).PosSemidef)
    (hker : ∀ j, KerLE (B j) (A j)) :
    List.TFAE
      [∀ p ∈ Set.Ioo (0 : ℝ) 2, Jp p 1 (∑ j, A j) (∑ j, B j) = ∑ j, Jp p 1 (A j) (B j),
       ∃ p ∈ Set.Ioo (0 : ℝ) 2, Jp p 1 (∑ j, A j) (∑ j, B j) = ∑ j, Jp p 1 (A j) (B j),
       ∀ j, ∀ t : ℝ,
         ipow (A j) t * ipow (B j) (-t) = ipow (∑ i, A i) t * ipow (∑ i, B i) (-t) * suppProj (B j),
       ∃ D : ι → Matrix n n ℂ, (∀ j, (D j).PosSemidef) ∧
         (∀ j, LinearMap.ker (Matrix.toLin' (D j)) = LinearMap.ker (Matrix.toLin' (B j))) ∧
         (∀ j, A j * D j = D j * A j ∧ B j * D j = D j * B j) ∧
         (∀ j, A j = (∑ i, A i) * ginv (∑ i, D i) * D j ∧
           B j = (∑ i, B i) * ginv (∑ i, D i) * D j)] := by sorry

end JencovaRuskai
