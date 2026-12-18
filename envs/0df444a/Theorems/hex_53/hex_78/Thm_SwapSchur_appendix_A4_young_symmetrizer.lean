-- Prove2me | Theorems.hex_53.hex_78.Thm_SwapSchur_appendix_A4_young_symmetrizer
-- name    : SwapSchur.appendix_A4_young_symmetrizer
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:25:20.763341+00:00
-- url     : https://prove2.me/theorems/53785cd2-aec6-5f51-bd74-37cb95b86994
-- title:
--   Appendix A 4: |ϕ_λ⟩ is an eigenvector with nonzero eigenvalue of the column-reading Young symmetrizer, and |η_λ⟩ ∝ |y(T)⟩
-- statement:
--   Let $T$ be the column-reading tableau of $\lambda\vdash n$ (boxes numbered down each column, left to right) and $Y_{\lambda,T}=\frac{\dim P_\lambda}{n!}(\sum_{c\in C_T}\mathrm{sgn}(c)P_c)(\sum_{r\in R_T}P_r)$. Then
--
--   1. $Y_{\lambda,T}|\phi_\lambda\rangle=c\,|\phi_\lambda\rangle$ for some $c\neq0$ (Eq. (A56));
--   2. $|\eta_\lambda\rangle\propto|y(T)\rangle$ (Eq. (A59)): the image under $Y_{\lambda,T}$ of the $\lambda$-isotypic component ($=Q^d_\lambda\otimes\mathrm{span}\{|y(T)\rangle\}$) is $\mathrm{span}\{U^{\otimes n}|\phi_\lambda\rangle:U\in SU(d)\}$ ($=Q^d_\lambda\otimes\mathrm{span}\{|\eta_\lambda\rangle\}$).
--
--   Differences from the source:
--   - reading: "|η_λ⟩ ∝ |y(T)⟩" (A59), |y(T)⟩ spanning the image of Ỹ_{λ,T} in P_λ → Y_{λ,T}(range Π_λ) = span{U^{⊗n} ϕ_λ : U ∈ SU(d)}; reason: Y_{λ,T} = I ⊗ Ỹ_{λ,T} on the isotypic component (Eq. (15)) has image Q^d_λ ⊗ span{|y(T)⟩}, and ϕ_λ = ψ_λ ⊗ η_λ generates Q^d_λ ⊗ span{|η_λ⟩} under SU(d); basis-free
-- source:
--   Brahmachari, Jakab, Pfister, Marvian, arXiv:2610.02103v1, Unnumbered result (Appendix A 4, Eqs. (A56), (A59)), p. 26

import Mathlib
import Definitions.hex_a9.hex_24.Def_SwapSchur_Channels

set_option autoImplicit false

open scoped Matrix BigOperators Kronecker ComplexOrder

namespace SwapSchur

open QAlgorithms.Schur

/-- **Unnumbered result of Appendix A 4** (Eqs. (A56), (A59)), arXiv:2610.02103v1, pp. 26-28.
For the column-reading tableau `T` of `λ` (boxes numbered down each column, left to right) and the
Young symmetrizer `Y_{λ,T} = (dim P_λ/n!)(Σ_{c ∈ C_T} sgn(c) P_c)(Σ_{r ∈ R_T} P_r)`:
(i) `|ϕ_λ⟩` is an eigenvector of `Y_{λ,T}` with nonzero eigenvalue (Eq. (A56));
(ii) `|η_λ⟩ ∝ |y(T)⟩` (Eq. (A59)), in basis-free form: the image under `Y_{λ,T}` of the
`λ`-isotypic component (`= Q^d_λ ⊗ span{|y(T)⟩}`) equals `span{U^{⊗n}|ϕ_λ⟩ : U ∈ SU(d)}`
(`= Q^d_λ ⊗ span{|η_λ⟩}`). -/
theorem appendix_A4_young_symmetrizer {n d : ℕ} (lam : Partition d n) :
    let φ : Vec n d := repState n d lam.val
    (∃ c : ℂ, c ≠ 0 ∧ youngSym lam *ᵥ φ = c • φ) ∧
    Submodule.map (Matrix.mulVecLin (youngSym lam))
        (LinearMap.range (Matrix.mulVecLin (isotypicProjector lam))) =
      Submodule.span ℂ (Set.range fun U : Matrix.specialUnitaryGroup (Fin d) ℂ =>
        tensorPow (ι := Fin n) (U : Matrix (Fin d) (Fin d) ℂ) *ᵥ φ) := by sorry

end SwapSchur
