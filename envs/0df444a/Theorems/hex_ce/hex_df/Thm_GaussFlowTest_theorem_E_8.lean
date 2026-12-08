-- Prove2me | Theorems.hex_ce.hex_df.Thm_GaussFlowTest_theorem_E_8
-- name    : GaussFlowTest.theorem_E_8
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:26:45.802757+00:00
-- url     : https://prove2.me/theorems/cedf8816-1073-537f-834f-b04942319c9e
-- title:
--   Theorem E.8 — Hessian identity $\sum_j\mathrm{Hess}_SR(\psi)[v_j,v_j]=-4p(\psi)\langle\psi^{\otimes q},(C^*I-C)\psi^{\otimes q}\rangle$ at critical points
-- statement:
--   Let $H$ be finite-dimensional, $q\ge2$, $H_1,\dots,H_s$ Hermitian with $\sum_jH_j^2=cI$ (E.43), $T_j=\sum_aH_j^{(a)}$, $C=\sum_jT_j^2$ (E.44), $P$ the projector onto the eigenspace of the largest eigenvalue $C^*$ of $C$ with $[P,T_j]=0$, and $p(\psi)>0$ for every unit $\psi$ (E.45). At every critical point $\psi$ of $R=1-p$ on the unit sphere, with $\mu_j=\langle\psi,H_j\psi\rangle$ and $v_j=(H_j-\mu_j)\psi$ (E.46): $\sum_j\mathrm{Hess}_SR(\psi)[v_j,v_j]=-4p(\psi)\langle\psi^{\otimes q},(C^*I-C)\psi^{\otimes q}\rangle$ (E.47); and every critical point with $R>0$ lies on a smooth curve of unit vectors along which $R$ has a strictly negative second derivative.
--
--   Differences from the source:
--   - encoding: Hilbert space $H$ and $H^{\otimes q}$ → $\ell^2(\iota)$ and $\ell^2(\mathrm{Fin}\,q\to\iota)$, copies 0-based, projectors given by their closed ranges; reason: every Hilbert space has an orthonormal basis; same instances
--   - encoding: $[P,T_j]=0$ → $T_j$ maps $\ker(C-C^*)$ into itself; reason: equivalent for Hermitian $T_j$
--   - encoding: $\mathrm{Hess}_SR(\psi)[v,v]$ at a critical point → `IsSphereHess`: the second derivative of $R$ along every $C^2$ curve of unit vectors with velocity $v$; reason: Section C 4 a: at a critical point it depends only on $v$
-- source:
--   arXiv:2609.40270v1, Theorem E.8, p. 50

import Definitions.hex_38.hex_b6.Def_GaussFlowTest_MatOps
import Definitions.hex_e3.hex_c6.Def_GaussFlowTest_Basic
import Definitions.hex_99.hex_10.Def_GaussTesting_annihilator

namespace GaussFlowTest

open GaussTesting Asymptotics
/-- **Theorem E.8** (Hessian identity), arXiv:2609.40270v1, p. 50.
`H` finite-dimensional, `q ≥ 2`, Hermitian `H₁, …, H_s` with `∑ H_j² = cI` (E.43),
`T_j = ∑_a H_j^{(a)}`, `C = ∑ T_j²` (E.44), `P` the projector onto the eigenspace of the largest
eigenvalue `C*` of `C`, `[P, T_j] = 0`, and `p(ψ) > 0` for every unit `ψ` (E.45). At a critical point
`ψ` of `R = 1 − p`, with `µ_j = ⟨ψ, H_j ψ⟩`, `v_j = (H_j − µ_j)ψ` (E.46):
`∑_j Hess_S R(ψ)[v_j, v_j] = −4 p(ψ)⟨ψ^{⊗q}, (C* I − C) ψ^{⊗q}⟩` (E.47); consequently every critical
point with `R > 0` has a smooth curve of unit vectors along which `R` has negative second derivative.

**Formalization Note.** `[P, T_j] = 0` is written `T_j (ker(C − C*)) ⊆ ker(C − C*)`, equivalent for
Hermitian `T_j`. -/
theorem theorem_E_8 {ι : Type*} [Fintype ι] [DecidableEq ι] (q s : ℕ) (hq : 2 ≤ q)
    (H : Fin s → Matrix ι ι ℂ) (hH : ∀ j, (H j).IsHermitian) (c : ℝ)
    (hc : ∑ j, H j * H j = (c : ℂ) • (1 : Matrix ι ι ℂ))
    (T : Fin s → Matrix (Fin q → ι) (Fin q → ι) ℂ) (hT : ∀ j, T j = ∑ a, onCopy a (H j))
    (C : Matrix (Fin q → ι) (Fin q → ι) ℂ) (hC : C = ∑ j, T j * T j) (Cstar : ℝ)
    (hCstar : IsGreatest {μ : ℝ | ∃ x : (Fin q → ι) → ℂ, x ≠ 0 ∧ C.mulVec x = (μ : ℂ) • x} Cstar)
    (hcomm : ∀ j (x : (Fin q → ι) → ℂ), (C - (Cstar : ℂ) • 1).mulVec x = 0 →
      (C - (Cstar : ℂ) • 1).mulVec ((T j).mulVec x) = 0)
    (hp : ∀ ψ : Ell2 ι, ‖ψ‖ = 1 → 0 < accProb (matKer (C - (Cstar : ℂ) • 1)) ψ) :
    ∀ ψ : Ell2 ι, ‖ψ‖ = 1 → IsSphereCritical (rejProb (matKer (C - (Cstar : ℂ) • 1))) ψ →
      (∀ v : Fin s → Ell2 ι, (∀ j x, v j x = ((H j - (∑ y, star (ψ y) * (H j).mulVec (fun z => ψ z) y) •
          (1 : Matrix ι ι ℂ)).mulVec (fun z => ψ z)) x) →
        ∀ h : Fin s → ℝ, (∀ j, IsSphereHess (rejProb (matKer (C - (Cstar : ℂ) • 1))) ψ (v j) (h j)) →
          ∑ j, h j = -4 * accProb (matKer (C - (Cstar : ℂ) • 1)) ψ *
            (∑ x, star (tpow q ψ x) * (((Cstar : ℂ) • 1 - C).mulVec (fun y => tpow q ψ y)) x).re) ∧
      (0 < rejProb (matKer (C - (Cstar : ℂ) • 1)) ψ →
        HasNegCurvatureCurve ⊤ (rejProb (matKer (C - (Cstar : ℂ) • 1))) ψ) := by sorry

end GaussFlowTest
