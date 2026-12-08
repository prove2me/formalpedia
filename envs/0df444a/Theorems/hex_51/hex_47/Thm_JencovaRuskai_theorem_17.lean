-- Prove2me | Theorems.hex_51.hex_47.Thm_JencovaRuskai_theorem_17
-- name    : JencovaRuskai.theorem_17
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:09:47.76173+00:00
-- url     : https://prove2.me/theorems/5147d33e-9ce1-5f18-b3e3-b5e0a8318fca
-- title:
--   Theorem 17 (corrected: no equality clause for (66c) at $p=1$): monotonicity of $\hat\Psi_{(p,1)}$, $\Psi_{(p,1)}$ under $\operatorname{Tr}_1$ with the SSA equality conditions
-- statement:
--   Let $A_{123}$ be positive semidefinite on $\mathcal H_1\otimes\mathcal H_2\otimes\mathcal H_3$ and $A_{23}=\operatorname{Tr}_1A_{123}$; $\Psi$, $\hat\Psi$ of $A_{23}$ are taken for the bipartition $2|3$ and of $A_{123}$ for $12|3$. Then
--   $$\hat\Psi_{(p,1)}(A_{23})\le\hat\Psi_{(p,1)}(A_{123}),\ p\in(0,2)\ (66a);\quad\Psi_{(p,1)}(A_{23})\ge\Psi_{(p,1)}(A_{123}),\ p\in(0,1)\ (66b);\quad\Psi_{(p,1)}(A_{23})\le\Psi_{(p,1)}(A_{123}),\ p\in[1,2)\ (66c).$$
--   Moreover equality holds if and only if the conditions of Corollary 13 are satisfied: in (66a) for every $p\in(0,2)$, in (66b) for every $p\in(0,1)$, and in (66c) for every $p\in(1,2)$.
--
--   Differences from the source:
--   - correction: "equality holds if and only if the conditions of Corollary 13 are satisfied" for all three inequalities, including (66c) at p = 1 → the equality characterization for (66c) on p ∈ (1, 2); the inequality (66c) keeps p ∈ [1, 2); reason: Ψ_(1,1)(A) = Tr A for every A, so (66c) at p = 1 is always an equality, while the Corollary 13 structure forces equality in SSA (35) and so fails whenever SSA is strict, e.g. for the three-qubit GHZ state A_123 = |GHZ⟩⟨GHZ|, where S(A_12) + S(A_23) − S(A_2) − S(A_123) = log 2 > 0. Excluded case: equality in (66c) at p = 1 (equality in (66a) at p = 1 keeps its characterization, by SSA)
--   - reading: A_123 unqualified → positive semidefinite; reason: the paper's > 0 is semidefinite; the equality conditions are those of Corollary 13, stated for semidefinite matrices
--   - encoding: Ψ(A_23), Ψ(A_123) → psi of the bipartite matrices A_23 on H_2 ⊗ H_3 and A_123 regrouped on (H_1 ⊗ H_2) ⊗ H_3; reason: the bipartitions 2|3 and 12|3 of the proof
--   - encoding: M_d (and H_1, H_2, H_3) of dimension ≥ 1 → Matrix n n ℂ over a nonempty finite index type (`[Nonempty n]`); reason: n ≃ Fin d; the same matrices
--   - encoding: H_1 ⊗ H_2 (⊗ H_3), partial traces Tr_1, Tr_2, Tr_3, X ⊗ I → matrices indexed by m × n and m × (n × k), the published WildeQIT.partialTraceLeft / partialTraceRight, ptr3, ptrMid, Kronecker ⊗ₖ; reason: a fixed basis convention; the subscripts name the remaining systems exactly as in the paper
--   - encoding: traces of products such as Tr K*A^pKB^{1−p}, Tr KK*A log A (real numbers) → the real part of Matrix.trace; reason: on the stated domain these traces are real, so taking the real part changes no value
-- source:
--   Jenčová, Ruskai, A Unified Treatment of Convexity of Relative Entropy and Related Trace Functions, with Conditions for Equality, arXiv:0903.2895v4, Theorem 17, p. 20

import Mathlib
import Definitions.hex_67.hex_19.Def_WildeQIT_partialTrace
import Definitions.hex_05.hex_2f.Def_JencovaRuskai_PartialTrace
import Definitions.hex_a0.hex_24.Def_JencovaRuskai_BlockStructure
import Definitions.hex_e8.hex_ca.Def_JencovaRuskai_CarlenLieb

set_option autoImplicit false

open Matrix
open scoped ComplexOrder Kronecker

namespace JencovaRuskai

/-- arXiv:0903.2895v4, Theorem 17, p. 20 (PDF 45), equality clause of (66c) restricted to
`p ∈ (1, 2)`. For `A_123` positive semidefinite on `H_1 ⊗ H_2 ⊗ H_3` and `A_23 = Tr_1 A_123`, with
`Ψ`, `Ψ̂` of `A_23` for the bipartition `2|3` and of `A_123` for `12|3`:
(66a) `Ψ̂_(p,1)(A_23) ≤ Ψ̂_(p,1)(A_123)` for `p ∈ (0, 2)`;
(66b) `Ψ_(p,1)(A_23) ≥ Ψ_(p,1)(A_123)` for `p ∈ (0, 1)`;
(66c) `Ψ_(p,1)(A_23) ≤ Ψ_(p,1)(A_123)` for `p ∈ [1, 2)`;
and equality holds if and only if the conditions of Corollary 13 hold: in (66a) for every
`p ∈ (0, 2)`, in (66b) for every `p ∈ (0, 1)`, in (66c) for every `p ∈ (1, 2)`. -/
theorem theorem_17 {m n k : Type} [Fintype m] [DecidableEq m] [Nonempty m] [Fintype n] [DecidableEq n] [Nonempty n]
    [Fintype k] [DecidableEq k] [Nonempty k] (A : Matrix (m × (n × k)) (m × (n × k)) ℂ) (hA : A.PosSemidef) :
    (∀ p ∈ Set.Ioo (0 : ℝ) 2, psiHat p (WildeQIT.partialTraceLeft A) ≤ psiHat p (assoc12 A)) ∧
    (∀ p ∈ Set.Ioo (0 : ℝ) 1, psi p (assoc12 A) ≤ psi p (WildeQIT.partialTraceLeft A)) ∧
    (∀ p ∈ Set.Ico (1 : ℝ) 2, psi p (WildeQIT.partialTraceLeft A) ≤ psi p (assoc12 A)) ∧
    (∀ p ∈ Set.Ioo (0 : ℝ) 2, psiHat p (WildeQIT.partialTraceLeft A) = psiHat p (assoc12 A) ↔ IsMarkovBlock A) ∧
    (∀ p ∈ Set.Ioo (0 : ℝ) 1, psi p (WildeQIT.partialTraceLeft A) = psi p (assoc12 A) ↔ IsMarkovBlock A) ∧
    (∀ p ∈ Set.Ioo (1 : ℝ) 2, psi p (WildeQIT.partialTraceLeft A) = psi p (assoc12 A) ↔ IsMarkovBlock A) := by sorry

end JencovaRuskai
