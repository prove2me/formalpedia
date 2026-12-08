-- Prove2me | Theorems.hex_d1.hex_38.Thm_JencovaRuskai_theorem_12
-- name    : JencovaRuskai.theorem_12
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:08:50.151484+00:00
-- url     : https://prove2.me/theorems/d1387bf4-861f-55bb-ad88-095a41c123ec
-- title:
--   Theorem 12: equality in monotonicity under $\operatorname{Tr}_1$ ($K=I$) iff the block structure $A_{12}=\oplus A^L_\nu\otimes A^R_\nu$, $B_{12}=\oplus A^L_\nu\otimes B^R_\nu$
-- statement:
--   Let $A_{12},B_{12}$ be positive semidefinite on $\mathcal H_1\otimes\mathcal H_2$ with $\ker B_{12}\subseteq\ker A_{12}$, and $p\in(0,2)$. Equality $J_p(I,A_2,B_2)=J_p(I,A_{12},B_{12})$ in (28) ($A_2=\operatorname{Tr}_1A_{12}$, $B_2=\operatorname{Tr}_1B_{12}$, $K_{12}=I_{12}$) holds if and only if
--   (i) $\mathcal H_2=\bigoplus_\nu\mathcal H^L_\nu\otimes\mathcal H^R_\nu$,
--   (ii) $A_{12}=\bigoplus_\nu A^L_\nu\otimes A^R_\nu$ with $A^L_\nu\in B(\mathcal H_1\otimes\mathcal H^L_\nu)^+$, $A^R_\nu\in B(\mathcal H^R_\nu)^+$,
--   (iii) $B_{12}=\bigoplus_\nu B^L_\nu\otimes B^R_\nu$ with $B^L_\nu\in B(\mathcal H_1\otimes\mathcal H^L_\nu)^+$, $B^R_\nu\in B(\mathcal H^R_\nu)^+$,
--   (iv) $A^L_\nu=B^L_\nu$ for all $\nu$.
--
--   Differences from the source:
--   - reading: H_2 = ⊕_n H^L_n ⊗ H^R_n → a finite family of dimensions l_ν, r_ν and a unitary W from ℂ^{d_2} onto ⊕_ν ℂ^{l_ν} ⊗ ℂ^{r_ν}; reason: a direct-sum decomposition of a Hilbert space is a unitary identification; summands of dimension 0 contribute nothing
--   - reading: equality in (28) with no range of p → the equivalence for each fixed p ∈ (0, 2); reason: Section 3 works in (0, 2); the proof passes through Theorem 10 (b)
--   - encoding: conditions (ii)-(iv) with B^L_ν = A^L_ν → one family A^L_ν used in both block forms; reason: condition (iv) substituted
--   - encoding: J_p(I, A, B) for positive semidefinite A, B with ker B ⊆ ker A, extended by continuity with the conventions of Section 1.2 → Jp p 1 A B with B^{1−p}, log B, B^{−1} and A log A computed by cfc, where 0^q = 0 (q ≠ 0), log 0 = 0 and 0⁻¹ = 0; reason: these conventions put every function on the support of B and give 0 log 0 = 0, which is the continuous extension of Section 3.2
--   - encoding: M_d (and H_1, H_2, H_3) of dimension ≥ 1 → Matrix n n ℂ over a nonempty finite index type (`[Nonempty n]`); reason: n ≃ Fin d; the same matrices
--   - encoding: H_1 ⊗ H_2 (⊗ H_3), partial traces Tr_1, Tr_2, Tr_3, X ⊗ I → matrices indexed by m × n and m × (n × k), the published WildeQIT.partialTraceLeft / partialTraceRight, ptr3, ptrMid, Kronecker ⊗ₖ; reason: a fixed basis convention; the subscripts name the remaining systems exactly as in the paper
--   - encoding: traces of products such as Tr K*A^pKB^{1−p}, Tr KK*A log A (real numbers) → the real part of Matrix.trace; reason: on the stated domain these traces are real, so taking the real part changes no value
-- source:
--   Jenčová, Ruskai, A Unified Treatment of Convexity of Relative Entropy and Related Trace Functions, with Conditions for Equality, arXiv:0903.2895v4, Theorem 12, p. 15

import Mathlib
import Definitions.hex_67.hex_19.Def_WildeQIT_partialTrace
import Definitions.hex_12.hex_66.Def_JencovaRuskai_Jp
import Definitions.hex_05.hex_2f.Def_JencovaRuskai_PartialTrace
import Definitions.hex_a0.hex_24.Def_JencovaRuskai_BlockStructure

set_option autoImplicit false

open Matrix
open scoped ComplexOrder Kronecker

namespace JencovaRuskai

/-- arXiv:0903.2895v4, Theorem 12, p. 15 (PDF 40): equality in monotonicity under `Tr_1` for
`K_12 = I_12`. Let `A_12, B_12` be positive semidefinite on `H_1 ⊗ H_2` with
`ker B_12 ⊆ ker A_12` and `p ∈ (0, 2)`. Equality `J_p(I, A_2, B_2) = J_p(I, A_12, B_12)` in (28)
(`A_2 = Tr_1 A_12`, `B_2 = Tr_1 B_12`) holds if and only if (i) `H_2 = ⊕_ν H^L_ν ⊗ H^R_ν` (up to a
unitary identification), (ii) `A_12 = ⊕_ν A^L_ν ⊗ A^R_ν`, (iii) `B_12 = ⊕_ν B^L_ν ⊗ B^R_ν` with
`A^L_ν, B^L_ν ∈ B(H_1 ⊗ H^L_ν)⁺`, `A^R_ν, B^R_ν ∈ B(H^R_ν)⁺`, and (iv) `A^L_ν = B^L_ν` for all `ν`. -/
theorem theorem_12 {m n : Type} [Fintype m] [DecidableEq m] [Nonempty m] [Fintype n] [DecidableEq n] [Nonempty n]
    (A B : Matrix (m × n) (m × n) ℂ) (hA : A.PosSemidef) (hB : B.PosSemidef) (hker : KerLE B A)
    (p : ℝ) (hp0 : 0 < p) (hp2 : p < 2) :
    Jp p 1 (WildeQIT.partialTraceLeft A) (WildeQIT.partialTraceLeft B) = Jp p 1 A B ↔ IsMPTBlockPair A B := by sorry

end JencovaRuskai
