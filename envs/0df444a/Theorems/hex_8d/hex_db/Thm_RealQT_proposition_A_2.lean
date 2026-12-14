-- Prove2me | Theorems.hex_8d.hex_db.Thm_RealQT_proposition_A_2
-- name    : RealQT.proposition_A_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:25:26.314065+00:00
-- url     : https://prove2.me/theorems/8ddb34db-52ac-5389-8696-0bc72beba02c
-- title:
--   Proposition A.2 — properties of the standard mapping $\bar\Gamma$
-- statement:
--   For all complex $A,B\in\mathbb C^{d\times d}$ and real $a,b$, the standard mapping is a $\ast$-algebra homomorphism:
--
--   $$
--   \bar\Gamma\{aA+bB\}=a\bar\Gamma\{A\}+b\bar\Gamma\{B\},\qquad \bar\Gamma\{AB\}=\bar\Gamma\{A\}\bar\Gamma\{B\},\qquad \bar\Gamma\{A^\dagger\}=\bar\Gamma\{A\}^T.
--   $$
--
--   Restricted to self-adjoint matrices it is
--
--   1. positive-semidefiniteness preserving, $A\succeq0\Rightarrow\bar\Gamma\{A\}\succeq0$;
--   2. unital, $\bar\Gamma\{\mathbb 1_d\}=\mathbb 1_{2d}$;
--   3. trace-rescaling, $\operatorname{tr}A=\tfrac12\operatorname{tr}\bar\Gamma\{A\}$;
--   4. isometric up to a constant, $\operatorname{tr}[A^\dagger B]=\tfrac12\operatorname{tr}[\bar\Gamma\{A\}^T\bar\Gamma\{B\}]$.
--
--   These are the properties that make $\bar\Gamma$ carry states to states and Born probabilities to Born probabilities.
--
--   Differences from the source:
--   - encoding: $\mathbb C^{d\times d}$ and $\mathbb R^{2d\times2d}$ → matrices indexed by a finite type $\iota$ and by $\{0,1\}\times\iota$; reason: standard basis, phase factor first
-- source:
--   Hoffreumon & Woods, Quantum theory based on real numbers cannot be experimentally falsified, arXiv:2603.19208v1, p. 24 (PDF p. 24), Proposition A.2, eqs. (19)–(20)

import Mathlib
import Definitions.hex_fb.hex_a3.Def_RealQT_Ibar
import Definitions.hex_12.hex_b8.Def_RealQT_stdMap

open scoped Kronecker Matrix ComplexOrder

namespace RealQT

/-- **Proposition A.2** (properties of the standard mapping, eqs. (19)–(20), p. 24).
`Γ̄` is a ∗-algebra homomorphism: real-linear (19a), multiplicative (19b), `Γ̄{A†} = Γ̄{A}ᵀ` (19c).
On self-adjoint matrices it is positive-semidefiniteness preserving (20a), unital (20b),
trace-rescaling `tr A = ½ tr Γ̄{A}` (20c), and isometric up to a constant,
`tr[A†B] = ½ tr[Γ̄{A}ᵀ Γ̄{B}]` (20d). -/
theorem proposition_A_2 {ι : Type*} [Fintype ι] [DecidableEq ι] :
    (∀ (A B : Matrix ι ι ℂ) (a b : ℝ), stdMap (a • A + b • B) = a • stdMap A + b • stdMap B) ∧
    (∀ A B : Matrix ι ι ℂ, stdMap (A * B) = stdMap A * stdMap B) ∧
    (∀ A : Matrix ι ι ℂ, stdMap Aᴴ = (stdMap A)ᵀ) ∧
    (∀ A : Matrix ι ι ℂ, A.PosSemidef → (stdMap A).PosSemidef) ∧
    stdMap (1 : Matrix ι ι ℂ) = 1 ∧
    (∀ A : Matrix ι ι ℂ, A.IsHermitian → A.trace = (((stdMap A).trace / 2 : ℝ) : ℂ)) ∧
    (∀ A B : Matrix ι ι ℂ, A.IsHermitian → B.IsHermitian →
      (Aᴴ * B).trace = ((((stdMap A)ᵀ * stdMap B).trace / 2 : ℝ) : ℂ)) := by sorry

end RealQT
