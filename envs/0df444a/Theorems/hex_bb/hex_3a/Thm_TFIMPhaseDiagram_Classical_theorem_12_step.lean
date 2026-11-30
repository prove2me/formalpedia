-- Prove2me | Theorems.hex_bb.hex_3a.Thm_TFIMPhaseDiagram_Classical_theorem_12_step
-- name    : TFIMPhaseDiagram.Classical.theorem_12_step
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-11-27T14:14:56.1732+00:00
-- url     : https://prove2.me/theorems/bb3a8b0e-e9e6-417f-980b-2f0e2527be41
-- title:
--   Theorem 12 (part 1): one exact block Glauber step in $O(nM)$
-- statement:
--   Fix $n\ge1$ and $M\ge3$. Let $(K_i,w_i)_{i\le n}$ be well-defined cycle specifications (ordinary or parity cycles, with finite or pinning fields and a positive normalizer). Let $\eta\ge0$ be such that every $K_i$ is bounded by the coupling $K_M(\eta)$, with the infinite bound when $\eta=0$, and let $J$ be a symmetric $n\times n$ matrix. Put $\pi=\bigotimes_i\pi_i$, the product of the cycle laws, and
--   $$W(s)=\frac1{2M}\sum_{i,j}J_{ij}\langle s_i,s_j\rangle,\qquad \mu_\lambda=T_{\lambda W}\pi,\qquad L=n\lceil\|J\|_\infty\rceil+1 .$$
--   Write $\Delta(J)$ for the spectral width of $J$ and $\alpha_M(\eta)$ for the mesh-dependent semi-log-concavity constant.
--
--   There is one uniform admissible Real-RAM program and an absolute constant $a$ with the following property. For every $\lambda\in[0,1]$ and every configuration $x$ with $\pi_i(x_i)>0$ for all $i$, on input $(n,M,J,(K_i,w_i),\lambda,x)$ the program halts within $a\,n\,M$ steps. Its output is distributed exactly as one step of block Glauber dynamics for $\mu_\lambda$ started from $x$.
--
--   This is the single-step clause of Theorem 12, part 1. The conditional law of one cycle is again a one-dimensional Ising cycle, whose parameters are computable in $O(nM)$ time.
-- source:
--   Thuy-Duong (June) Vuong, A computational phase diagram for the transverse field Ising model, STOC 2027 submission #739 (October 2026), canonical source.pdf SHA256 02138c3ee0da2e11c9830e41e823dc009b55592cecb60f77602c2a404f2ecfc7, printed p.8 = PDF p.8, Theorem 12, part 1; proof p.9 (Section A.2 'Proof of Theorem 12')

import Definitions.hex_5b.hex_51.Def_TFIMPhaseDiagram_Classical_sampling

set_option autoImplicit false
open MeasureTheory ProbabilityTheory InformationTheory
open scoped BigOperators
noncomputable section

namespace TFIMPhaseDiagram.Classical
/-- Theorem 12, p.8, part 1: one exact block Glauber step from a deterministic configuration
in O(nM) time (uniform program). -/
theorem theorem_12_step :
  ∃ (Pstep : RAMProgram) (a : ℕ), Admissible Pstep ∧ 0 < a ∧
    ∀ (n M : ℕ), 0 < n → 3 ≤ M →
    ∀ (K : Fin n → CycleParameters M) (w : Fin n → Fin M → Field),
    (∀ i, ValidCycle (K i) (w i)) →
    ∀ (J : Matrix (Fin n) (Fin n) ℝ), J.IsSymm →
    ∀ η : ℝ, 0 ≤ η → (∀ i, BoundedCycle η (K i)) →
    ∀ (lam : ℝ), 0 ≤ lam → lam ≤ 1 →
      ∀ x : Fin n → Spins M, (∀ i, 0 < specProb (K i) (w i) (x i)) →
        SamplesSystem Pstep (a*n*M) n M
          (systemInput K w J ++ [lam] ++ (List.finRange n).flatMap (fun i =>
            (List.finRange M).map (fun k => spin (x i k))))
          (systemRun K w J lam (Measure.dirac x) 1) 0 := by sorry
end TFIMPhaseDiagram.Classical
