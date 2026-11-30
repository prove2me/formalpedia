-- Prove2me | Theorems.hex_c0.hex_a5.Thm_TFIMPhaseDiagram_Classical_theorem_12_tv
-- name    : TFIMPhaseDiagram.Classical.theorem_12_tv
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T14:15:10.22038+00:00
-- url     : https://prove2.me/theorems/c0a52e12-1757-585c-bb4b-5ef7bb1e5422
-- title:
--   Theorem 12 (part 1): TV mixing after $2Cn\log(L/\epsilon)$ steps
-- statement:
--   Fix $n\ge1$ and $M\ge3$. Let $(K_i,w_i)_{i\le n}$ be well-defined cycle specifications (ordinary or parity cycles, with finite or pinning fields and a positive normalizer). Let $\eta\ge0$ be such that every $K_i$ is bounded by the coupling $K_M(\eta)$, with the infinite bound when $\eta=0$, and let $J$ be a symmetric $n\times n$ matrix. Put $\pi=\bigotimes_i\pi_i$, the product of the cycle laws, and
--   $$W(s)=\frac1{2M}\sum_{i,j}J_{ij}\langle s_i,s_j\rangle,\qquad \mu_\lambda=T_{\lambda W}\pi,\qquad L=n\lceil\|J\|_\infty\rceil+1 .$$
--   Write $\Delta(J)$ for the spectral width of $J$ and $\alpha_M(\eta)$ for the mesh-dependent semi-log-concavity constant.
--
--   Let $0\le\lambda\le1$ with $\lambda\Delta(J)\alpha_M(\eta)<1$, and put $C=(1-\lambda\Delta(J)\alpha_M(\eta))^{-1}$. Then for every $\epsilon\in(0,1)$ and every integer
--   $$t\ge 2Cn\log(L/\epsilon),$$
--   block Glauber dynamics for $\mu_\lambda$ started from $\pi$ satisfies $d_{\mathrm{TV}}(\pi^{(t)},\mu_\lambda)\le\epsilon$.
--
--   This is the mixing-time clause of Theorem 12, part 1.
-- source:
--   Thuy-Duong (June) Vuong, A computational phase diagram for the transverse field Ising model, STOC 2027 submission #739 (October 2026), canonical source.pdf SHA256 02138c3ee0da2e11c9830e41e823dc009b55592cecb60f77602c2a404f2ecfc7, printed p.8 = PDF p.8, Theorem 12, part 1; proof p.9 (Section A.2 'Proof of Theorem 12')

import Definitions.hex_5b.hex_51.Def_TFIMPhaseDiagram_Classical_sampling

set_option autoImplicit false
open MeasureTheory ProbabilityTheory InformationTheory
open scoped BigOperators
noncomputable section

namespace TFIMPhaseDiagram.Classical
/-- Theorem 12, p.8, part 1: TV mixing time of block Glauber dynamics started from π. -/
theorem theorem_12_tv :
    ∀ (n M : ℕ), 0 < n → 3 ≤ M →
    ∀ (K : Fin n → CycleParameters M) (w : Fin n → Fin M → Field),
    (∀ i, ValidCycle (K i) (w i)) →
    ∀ (J : Matrix (Fin n) (Fin n) ℝ), J.IsSymm →
    ∀ η : ℝ, 0 ≤ η → (∀ i, BoundedCycle η (K i)) →
    ∀ (lam : ℝ), 0 ≤ lam → lam ≤ 1 →
      lam*spectralWidth J*alphaMesh M η < 1 →
      let π := systemBase K w
      let L := annealingLength J
      let μ := systemTilt K w J lam
      let C := 1/(1-lam*spectralWidth J*alphaMesh M η)
      ∀ ε : ℝ, 0 < ε → ε < 1 →
        ∀ t : ℕ, (t : ℝ) ≥ 2*C*n*Real.log ((L : ℝ)/ε) →
          tv (systemRun K w J lam π t) μ ≤ ε := by sorry
end TFIMPhaseDiagram.Classical
