-- Prove2me | Theorems.hex_ad.hex_be.Thm_TFIMPhaseDiagram_Classical_theorem_12_kl
-- name    : TFIMPhaseDiagram.Classical.theorem_12_kl
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T14:14:55.224655+00:00
-- url     : https://prove2.me/theorems/adbe0ff5-993e-42ad-a192-ac76e78ccdbb
-- title:
--   Theorem 12 (part 1): KL contraction by $1-1/(Cn)$
-- statement:
--   Fix $n\ge1$ and $M\ge3$. Let $(K_i,w_i)_{i\le n}$ be well-defined cycle specifications (ordinary or parity cycles, with finite or pinning fields and a positive normalizer). Let $\eta\ge0$ be such that every $K_i$ is bounded by the coupling $K_M(\eta)$, with the infinite bound when $\eta=0$, and let $J$ be a symmetric $n\times n$ matrix. Put $\pi=\bigotimes_i\pi_i$, the product of the cycle laws, and
--   $$W(s)=\frac1{2M}\sum_{i,j}J_{ij}\langle s_i,s_j\rangle,\qquad \mu_\lambda=T_{\lambda W}\pi,\qquad L=n\lceil\|J\|_\infty\rceil+1 .$$
--   Write $\Delta(J)$ for the spectral width of $J$ and $\alpha_M(\eta)$ for the mesh-dependent semi-log-concavity constant.
--
--   Let $0\le\lambda\le1$ with $\lambda\Delta(J)\alpha_M(\eta)<1$, and put $C=(1-\lambda\Delta(J)\alpha_M(\eta))^{-1}$. Then for every initial probability law $\rho\ll\mu_\lambda$ and every $t\ge0$, block Glauber dynamics $\rho^{(t)}$ satisfies
--   $$D_{\mathrm{KL}}(\rho^{(t+1)}\|\mu_\lambda)\le\Big(1-\frac1{Cn}\Big)D_{\mathrm{KL}}(\rho^{(t)}\|\mu_\lambda).$$
--
--   This is the KL-contraction clause of Theorem 12, part 1. The source derives it from Theorem 13 and Lemma 14 after pushing the spins forward by $s\mapsto s/\sqrt M$.
-- source:
--   Thuy-Duong (June) Vuong, A computational phase diagram for the transverse field Ising model, STOC 2027 submission #739 (October 2026), canonical source.pdf SHA256 02138c3ee0da2e11c9830e41e823dc009b55592cecb60f77602c2a404f2ecfc7, printed p.8 = PDF p.8, Theorem 12, part 1; proof p.9 (Section A.2 'Proof of Theorem 12')

import Definitions.hex_5b.hex_51.Def_TFIMPhaseDiagram_Classical_sampling

set_option autoImplicit false
open MeasureTheory ProbabilityTheory InformationTheory
open scoped BigOperators
noncomputable section

namespace TFIMPhaseDiagram.Classical
/-- Theorem 12, p.8, part 1: KL contraction of block Glauber dynamics on μ_λ. -/
theorem theorem_12_kl :
    ∀ (n M : ℕ), 0 < n → 3 ≤ M →
    ∀ (K : Fin n → CycleParameters M) (w : Fin n → Fin M → Field),
    (∀ i, ValidCycle (K i) (w i)) →
    ∀ (J : Matrix (Fin n) (Fin n) ℝ), J.IsSymm →
    ∀ η : ℝ, 0 ≤ η → (∀ i, BoundedCycle η (K i)) →
    ∀ (lam : ℝ), 0 ≤ lam → lam ≤ 1 →
      lam*spectralWidth J*alphaMesh M η < 1 →
      let μ := systemTilt K w J lam
      let C := 1/(1-lam*spectralWidth J*alphaMesh M η)
      ∀ (ρ : Measure (Fin n → Spins M)), IsProbabilityMeasure ρ → ρ ≪ μ →
        ∀ t : ℕ, klDiv (systemRun K w J lam ρ (t+1)) μ ≤
          ENNReal.ofReal (1-1/(C*n)) * klDiv (systemRun K w J lam ρ t) μ := by sorry
end TFIMPhaseDiagram.Classical
