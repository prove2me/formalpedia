-- Prove2me | Theorems.hex_69.hex_6e.Thm_IncompatRoI_eq_E14
-- name    : IncompatRoI.eq_E14
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:37:00.250899+00:00
-- url     : https://prove2.me/theorems/696e9db5-56e8-5822-a932-7be4d18aa8aa
-- title:
--   Eq. (E14) — $\sum_i Q^{(i)}\preceq(1+(n-1)/d)\,1$
-- statement:
--   Let $A_1,\dots,A_n,R$ be copies of a $d$-dimensional system $A$, $n\ge1$, let $|\Phi\rangle_{A_iR}=d^{-1/2}\sum_{k}|k\rangle_{A_i}|k\rangle_R$ and $Q^{(i)}=|\Phi\rangle\langle\Phi|_{A_iR}\otimes1_{A_{j\ne i}}$. Then, in the Loewner order,
--   $$\sum_{i=1}^nQ^{(i)}_{A_1\cdots A_nR}\preceq\Big(1+\frac{n-1}{d}\Big)1_{A_1\cdots A_nR}.$$
--
--   This operator inequality is the key step of the lower bound in Proposition 2 and of the converse in Proposition 3.
--
--   Differences from the source:
--   - encoding: a quantum system with a finite-dimensional Hilbert space → a finite type `A` (the standard basis of ℂ^A) with `[Nonempty A]`; reason: excludes only the zero space, on which no state exists
--   - encoding: A d-dimensional, A_i systems of the same dimension as A → every A_i is a copy of A (the family `idFamily A n`), d = `Fintype.card A`; reason: a system of dimension d is determined up to isomorphism by d, and id_{A→A_i} is the identity under that identification
-- source:
--   arXiv:2605.11924v3, Appendix C, Eq. (E14), p. 25

import Mathlib
import Definitions.hex_c2.hex_46.Def_IncompatRoI_Examples

open scoped Matrix ComplexOrder

namespace IncompatRoI

/-- arXiv:2605.11924v3, **Appendix C, Eq. (E14)**, p. 25. With `A_1, …, A_n, R` copies of a
`d`-dimensional system and `Q^(i) = |Φ⟩⟨Φ|_{A_iR} ⊗ 1_{A_{j≠i}}`:
`Σ_i Q^(i) ⪯ (1 + (n - 1)/d) 1_{A_1⋯A_nR}`. -/
theorem eq_E14 (A : Type) [Fintype A] [DecidableEq A] [Nonempty A] (n : ℕ) (hn : 1 ≤ n) :
    ((((1 + ((n : ℝ) - 1) / (Fintype.card A : ℝ)) : ℝ) : ℂ) •
        (1 : Matrix (((j : Fin n) → (fun _ : Fin n => A) j) × A)
          (((j : Fin n) → (fun _ : Fin n => A) j) × A) ℂ) -
      ∑ i, projQ A n i).PosSemidef := by sorry

end IncompatRoI
