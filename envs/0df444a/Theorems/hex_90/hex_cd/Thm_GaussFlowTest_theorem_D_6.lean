-- Prove2me | Theorems.hex_90.hex_cd.Thm_GaussFlowTest_theorem_D_6
-- name    : GaussFlowTest.theorem_D_6
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:25:29.066676+00:00
-- url     : https://prove2.me/theorems/90cdd659-add5-5960-9505-64019b8db16c
-- title:
--   Theorem D.6 — gradient flow reaches $Z$ within length $q^{-1}\arcsin\sqrt{r_0/\kappa}$; $R\ge\kappa\sin^2(q\theta_Z)$ or $R\ge\kappa$
-- statement:
--   Let $q\ge2$, $P$ a permutation-invariant orthogonal projector on $H^{\otimes q}$ ($H$ possibly infinite-dimensional), $Z=\{g:\|g\|=1,R(g)=0\}\ne\emptyset$ (D.50) and $0<\kappa\le1$ with $\|\nabla R(\psi)\|^2\ge4q^2R(\psi)(\kappa-R(\psi))$ whenever $\|\psi\|=1$, $0<R(\psi)<\kappa$ (D.51). Then every unit $\psi$ with $r_0=R(\psi)<\kappa$ is joined to a point of $Z$ by a continuous path of unit vectors of length at most $q^{-1}\arcsin\sqrt{r_0/\kappa}$; consequently, for every unit $\psi$, $R(\psi)\ge\kappa\sin^2(q\theta_Z(\psi))$ if $\theta_Z(\psi)\le\pi/(2q)$ and $R(\psi)\ge\kappa$ if $\theta_Z(\psi)\ge\pi/(2q)$, where $\theta_Z=\arcsin d_Z$.
--
--   Differences from the source:
--   - encoding: Hilbert space $H$ and $H^{\otimes q}$ → $\ell^2(\iota)$ and $\ell^2(\mathrm{Fin}\,q\to\iota)$, copies 0-based, projectors given by their closed ranges; reason: every Hilbert space has an orthonormal basis; same instances
--   - encoding: a continuous path and its length → a curve continuous on $[0,1]$ from $\psi$ to a point of $Z$, length = its variation `eVariationOn` on $[0,1]$; reason: reparametrizing the flow on $[0,\infty]$ to $[0,1]$ changes neither the path nor its length
--   - encoding: the gradient hypothesis (D.51) → the bound for every $w$ with `IsSphereGrad (rejProb K) ψ w`; reason: the sphere gradient exists and is unique (Lemma D.1)
-- source:
--   arXiv:2609.40270v1, Theorem D.6, p. 30

import Definitions.hex_e3.hex_c6.Def_GaussFlowTest_Basic

namespace GaussFlowTest

open GaussTesting Asymptotics
/-- **Theorem D.6** (gradient flow and distance), arXiv:2609.40270v1, p. 30.
Let `q ≥ 2`, `P` permutation invariant, `Z = {g : ‖g‖ = 1, R(g) = 0} ≠ ∅` (D.50), `0 < κ ≤ 1`, and
`‖∇R(ψ)‖² ≥ 4q² R(ψ)(κ − R(ψ))` whenever `‖ψ‖ = 1`, `0 < R(ψ) < κ` (D.51). Every unit input with
rejection `r₀ < κ` is joined to a point of `Z` by a continuous path of unit vectors of length at most
`q⁻¹ arcsin √(r₀/κ)`; consequently `R(ψ) ≥ κ sin²(q θ_Z(ψ))` if `θ_Z(ψ) ≤ π/(2q)` and `R(ψ) ≥ κ`
if `θ_Z(ψ) ≥ π/(2q)`. The path is parametrized by `[0, 1]`; its length is its variation. -/
theorem theorem_D_6 {ι : Type*} (q : ℕ) (hq : 2 ≤ q) (K : ClosedSubmodule ℂ (Ell2 (Fin q → ι)))
    (hK : PermInvariant K) (hZ : (zeroSet K).Nonempty) (κ : ℝ) (hκ0 : 0 < κ) (hκ1 : κ ≤ 1)
    (hgrad : ∀ ψ : Ell2 ι, ‖ψ‖ = 1 → 0 < rejProb K ψ → rejProb K ψ < κ →
      ∀ w : Ell2 ι, IsSphereGrad (rejProb K) ψ w →
        4 * (q : ℝ) ^ 2 * (rejProb K ψ * (κ - rejProb K ψ)) ≤ ‖w‖ ^ 2) :
    (∀ ψ : Ell2 ι, ‖ψ‖ = 1 → rejProb K ψ < κ →
      ∃ γ : ℝ → Ell2 ι, ContinuousOn γ (Set.Icc 0 1) ∧ γ 0 = ψ ∧ γ 1 ∈ zeroSet K ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, ‖γ t‖ = 1) ∧
        eVariationOn γ (Set.Icc 0 1) ≤
          ENNReal.ofReal ((q : ℝ)⁻¹ * Real.arcsin (Real.sqrt (rejProb K ψ / κ)))) ∧
    ∀ ψ : Ell2 ι, ‖ψ‖ = 1 →
      (thetaT (zeroSet K) ψ ≤ Real.pi / (2 * q) →
        κ * Real.sin (q * thetaT (zeroSet K) ψ) ^ 2 ≤ rejProb K ψ) ∧
      (Real.pi / (2 * q) ≤ thetaT (zeroSet K) ψ → κ ≤ rejProb K ψ) := by sorry

end GaussFlowTest
