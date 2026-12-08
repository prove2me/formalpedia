-- Prove2me | Theorems.hex_9e.hex_a9.Thm_SmoothEntropyHT_eq_7
-- name    : SmoothEntropyHT.eq_7
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:03:51.300636+00:00
-- url     : https://prove2.me/theorems/9ea99051-ce66-5f3e-8928-11e21c3af6ea
-- title:
--   Eq. (7) — joint quasi-convexity of $D_{\max}$ and its classical-quantum form
-- statement:
--   Let $X$ be a finite set, $\rho_x,\sigma_x\ge0$ for $x\in X$, $\{p_x\}$ a probability distribution on $X$ and $\{|x\rangle\}$ orthonormal. Then
--   $$D_{\max}\Big(\sum_xp_x\rho_x\Big\|\sum_xp_x\sigma_x\Big)\le\max_{x:p_x>0}D_{\max}(\rho_x\|\sigma_x)=D_{\max}\Big(\sum_xp_x|x\rangle\langle x|\otimes\rho_x\Big\|\sum_xp_x|x\rangle\langle x|\otimes\sigma_x\Big).$$
--
--   Differences from the source:
--   - encoding: orthonormal rank-one projections |x><x| on some Hilbert space K → the standard basis of K = C^X; reason: an isometry maps any orthonormal family to the standard basis and D_max is invariant under it, so every instance has the same value
--   - encoding: max over x with p_x > 0 → iSup over x with 0 < p x in EReal; reason: a finite nonempty family (the p_x sum to 1), so the supremum is the maximum
--   - encoding: D_max with values in [-inf, +inf] (log 0 = -inf, +inf off support) → D_max valued in EReal; reason: Lean convention for the extended reals the paper uses; same instances, no default value of R's sSup/sInf/log enters
--   - encoding: finite-dimensional Hilbert spaces H (Sec. II standing assumption) → C^d for a finite type d; operators Matrix d d C; reason: every finite-dimensional Hilbert space is isometric to C^d; all quantities are basis independent
-- source:
--   Datta, Mosonyi, Hsieh, Brandão, A smooth entropy approach to quantum hypothesis testing and the classical capacity of quantum channels, arXiv:1106.3089v4, Eq. (7): joint quasi-convexity of D_max (Sec. II, PDF 5), p. 5

import Mathlib
import Definitions.hex_49.hex_f4.Def_SmoothEntropyHT_Divergences

open Matrix Filter Topology
open scoped ComplexOrder Kronecker

namespace SmoothEntropyHT

/-- Eq. (7), p. 5: for a finite set `X`, positive semidefinite `ρ_x, σ_x` and a probability
distribution `p` on `X`, `D_max` is jointly quasi-convex,
`D_max(Σ_x p_x ρ_x ‖ Σ_x p_x σ_x) ≤ max_{x : p_x > 0} D_max(ρ_x‖σ_x)`, and the maximum equals
`D_max(Σ_x p_x |x⟩⟨x| ⊗ ρ_x ‖ Σ_x p_x |x⟩⟨x| ⊗ σ_x)` for orthonormal `|x⟩` (here the standard
basis of `K = ℂ^X`). -/
theorem eq_7 {ι d : Type} [Fintype ι] [DecidableEq ι] [Fintype d] [DecidableEq d]
    (ρ σ : ι → Matrix d d ℂ) (hρ : ∀ x, (ρ x).PosSemidef) (hσ : ∀ x, (σ x).PosSemidef)
    (p : ι → ℝ) (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1) :
    Dmax (∑ x, ((p x : ℝ) : ℂ) • ρ x) (∑ x, ((p x : ℝ) : ℂ) • σ x)
        ≤ ⨆ (x : ι) (_ : 0 < p x), Dmax (ρ x) (σ x) ∧
      (⨆ (x : ι) (_ : 0 < p x), Dmax (ρ x) (σ x)) = Dmax (cqOp p ρ) (cqOp p σ) := by sorry

end SmoothEntropyHT
