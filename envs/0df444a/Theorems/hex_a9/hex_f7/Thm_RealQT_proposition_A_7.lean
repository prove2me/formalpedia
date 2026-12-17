-- Prove2me | Theorems.hex_a9.hex_f7.Thm_RealQT_proposition_A_7
-- name    : RealQT.proposition_A_7
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:25:50.43863+00:00
-- url     : https://prove2.me/theorems/a9f760c7-1fff-5723-ad5e-6a6c5a421dbb
-- title:
--   Proposition A.7 — properties of $\bar\Gamma^{(n)}$ (corrected: (25c)–(25d) for self-adjoint matrices)
-- statement:
--   Let $n\ge1$. The $n$-fold standard mapping is a $\ast$-algebra homomorphism (real-linear, multiplicative, $\bar\Gamma^{(n)}\{A^\dagger\}=\bar\Gamma^{(n)}\{A\}^T$) on all complex matrices, and
--
--   1. $A\succeq0\Rightarrow\bar\Gamma^{(n)}\{A\}\succeq0$;
--   2. $\bar\Gamma^{(n)}\{\mathbb 1_d\}=\bar I^{(n)}\otimes_K\mathbb 1_d$;
--   3. for Hermitian $A$: $\operatorname{tr}A=\tfrac12\operatorname{tr}\bar\Gamma^{(n)}\{A\}$;
--   4. for Hermitian $A,B$: $\operatorname{tr}[A^\dagger B]=\tfrac12\operatorname{tr}[\bar\Gamma^{(n)}\{A\}^T\bar\Gamma^{(n)}\{B\}]$.
--
--   $\bar\Gamma^{(n)}$ is not unital for $n\ge2$; it maps $\mathbb 1$ to the rank-$2d$ projector $\bar I^{(n)}\otimes\mathbb 1_d$.
--
--   Differences from the source:
--   - correction: (25c)–(25d) for any $A,B$ → (25c)–(25d) for Hermitian $A,B$; reason: they fail for non-Hermitian matrices: $A=i\mathbb 1_d$ gives $\operatorname{tr}A=di$ but $\tfrac12\operatorname{tr}\bar\Gamma^{(n)}\{A\}=0$; Proposition A.2 states the same clauses for self-adjoint matrices
--   - encoding: $\cong$ (phase factors moved to the left) → equality in the phase-left layout, rows indexed by $\{0,1\}^n\times\iota$; reason: the source's identification made explicit
--   - encoding: the $n$-fold matrices for $n\in\mathbb N$ → hypothesis $1\le n$; reason: Definition B.2 defines $\bar I^{(n)},\bar J^{(n)}$ only from $n=1$; Lean's placeholder at $n=0$ is excluded
-- source:
--   Hoffreumon & Woods, Quantum theory based on real numbers cannot be experimentally falsified, arXiv:2603.19208v1, p. 27 (PDF p. 27), Proposition A.7, eqs. (25a)–(25d)

import Mathlib
import Definitions.hex_fb.hex_a3.Def_RealQT_Ibar
import Definitions.hex_f1.hex_83.Def_RealQT_nGamma

open scoped Kronecker Matrix ComplexOrder

namespace RealQT

/-- **Proposition A.7** (properties of the n-fold standard mapping, eqs. (25a)–(25d), p. 27;
(25c)–(25d) corrected to self-adjoint matrices). For `n ≥ 1`, `Γ̄⁽ⁿ⁾` (phase-left layout) is a
∗-algebra homomorphism (real-linear, multiplicative, `Γ̄⁽ⁿ⁾{A†} = Γ̄⁽ⁿ⁾{A}ᵀ`), preserves positive
semidefiniteness (25a), sends `1_d` to `Ī⁽ⁿ⁾ ⊗ 1_d` (25b), and for Hermitian `A, B`:
`tr A = ½ tr Γ̄⁽ⁿ⁾{A}` (25c) and `tr[A†B] = ½ tr[Γ̄⁽ⁿ⁾{A}ᵀ Γ̄⁽ⁿ⁾{B}]` (25d). -/
theorem proposition_A_7 (n : ℕ) (hn : 1 ≤ n) {ι : Type*} [Fintype ι] [DecidableEq ι] :
    (∀ (A B : Matrix ι ι ℂ) (a b : ℝ),
      nGamma n (a • A + b • B) = a • nGamma n A + b • nGamma n B) ∧
    (∀ A B : Matrix ι ι ℂ, nGamma n (A * B) = nGamma n A * nGamma n B) ∧
    (∀ A : Matrix ι ι ℂ, nGamma n Aᴴ = (nGamma n A)ᵀ) ∧
    (∀ A : Matrix ι ι ℂ, A.PosSemidef → (nGamma n A).PosSemidef) ∧
    nGamma n (1 : Matrix ι ι ℂ) = Ibar n ⊗ₖ (1 : Matrix ι ι ℝ) ∧
    (∀ A : Matrix ι ι ℂ, A.IsHermitian → A.trace = (((nGamma n A).trace / 2 : ℝ) : ℂ)) ∧
    (∀ A B : Matrix ι ι ℂ, A.IsHermitian → B.IsHermitian →
      (Aᴴ * B).trace = ((((nGamma n A)ᵀ * nGamma n B).trace / 2 : ℝ) : ℂ)) := by sorry

end RealQT
