-- Prove2me | Theorems.hex_aa.hex_d0.Thm_RegChannelRenyi_lemma_3_8
-- name    : RegChannelRenyi.lemma_3_8
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:55:00.998116+00:00
-- url     : https://prove2.me/theorems/aad084dd-5eef-5fc8-a2d9-8120e7a6dacb
-- title:
--   Lemma 3.8: rank f_{s,A^{⊗m}}(ρ^{⊗m}) ≤ binom(m+d−1, d−1) ≤ (m+1)^{d−1} for pure ρ
-- statement:
--   Let $A>0$ act on $H=\mathbb C^d$ and let $\rho=|\psi\rangle\langle\psi|$ be a pure state. For $m\in\mathbb N$ and $s\in[0,1)$ let $\sigma_m:=f_{s,A^{\otimes m}}(\rho^{\otimes m})$. Then $\operatorname{rank}\sigma_m\le\binom{m+d-1}{d-1}\le(m+1)^{d-1}$ (60), where $d=\dim H$.
--
--   Differences from the source:
--   - reading: dim(A), where A is the positive definite matrix → d = dimension of the space H on which A acts (Fintype.card); reason: the letter A denotes the matrix here; dim(A) can only mean the dimension of its space
--   - generalization: m ∈ ℕ (m ≥ 1) → every m : ℕ, including m = 0; reason: the paper's ℕ starts at 1 (it divides by r ∈ ℕ in Appendix A, p. 20); at m = 0 both bounds equal 1 and σ_0 is the 1×1 matrix 1, so the added case holds and the statement specializes to the paper's m ≥ 1
-- source:
--   Schmitt and Sutter, arXiv:2609.29885v1, Lemma 3.8, p. 7

import Mathlib
import Definitions.hex_2c.hex_8d.Def_RegChannelRenyi_Variational

set_option autoImplicit false

open Matrix ComplexOrder MatrixMap Filter Topology

noncomputable section

namespace RegChannelRenyi

/-- Lemma 3.8 (arXiv:2609.29885v1, p. 7): for `A > 0` on `H = ℂ^d`, a pure state
`ρ = |ψ⟩⟨ψ|`, `m ∈ ℕ` and `s ∈ [0,1)`, `σ_m := f_{s,A^{⊗m}}(ρ^{⊗m})` satisfies
`rank σ_m ≤ binom(m + d − 1, d − 1) ≤ (m + 1)^{d−1}` (60), `d = dim H`. -/
theorem lemma_3_8 {d : Type} [Fintype d] [DecidableEq d] (A : Matrix d d ℂ) (hA : A.PosDef)
    (ψ : d → ℂ) (hψ : IsUnitVec ψ) (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s < 1) (m : ℕ) :
    (fsA s (kronPow A m) (kronPow (pureState ψ) m)).rank ≤
        Nat.choose (m + Fintype.card d - 1) (Fintype.card d - 1) ∧
      Nat.choose (m + Fintype.card d - 1) (Fintype.card d - 1) ≤
        (m + 1) ^ (Fintype.card d - 1) := by sorry

end RegChannelRenyi
