-- Prove2me | Theorems.hex_a9.hex_22.Thm_TFIMPhaseDiagram_Classical_theorem_12_run
-- name    : TFIMPhaseDiagram.Classical.theorem_12_run
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-11-27T14:51:00.757968+00:00
-- url     : https://prove2.me/theorems/a922839a-0ec1-5caf-a12e-461526dedb7e
-- title:
--   Theorem 12 (part 1): exact simulation of $t\ge 2Cn\log(L/\epsilon)$ Glauber steps from $\pi$
-- statement:
--   Fix $n\ge1$ and $M\ge3$. Let $(K_i,w_i)$ be well-defined cycle specifications, let $\eta\ge0$ bound them, and let $J$ be symmetric. Let $\pi=\bigotimes_i\pi_i$, $\mu_\lambda=T_{\lambda W}\pi$ and $L=n\lceil\|J\|_\infty\rceil+1$.
--
--   There is one uniform admissible Real-RAM program and an absolute constant $a$ with the following property. Let $0\le\lambda\le1$ with $\lambda\Delta(J)\alpha_M(\eta)<1$, put $C=(1-\lambda\Delta(J)\alpha_M(\eta))^{-1}$, and let $\epsilon\in(0,1)$. On input $(n,M,J,(K_i,w_i),\lambda,\epsilon)$ the program simulates block Glauber dynamics for $\mu_\lambda$ exactly: for some number of steps
--   $$t\ge 2Cn\log(L/\epsilon),$$
--   it halts within $a\,n\,M\,(1+\lceil 2Cn\log(L/\epsilon)\rceil)$ steps, and its output is distributed exactly as $\pi^{(t)}$.
--
--   This is the algorithm behind the approximate-sampling clause of Theorem 12, part 1: sample $\pi$ in $O(nM)$ time and then perform $t$ exact block Glauber steps of $O(nM)$ time each. Combined with the mixing-time clause it gives the approximate sampler.
-- source:
--   Thuy-Duong (June) Vuong, A computational phase diagram for the transverse field Ising model, STOC 2027 submission #739 (October 2026), canonical source.pdf SHA256 02138c3ee0da2e11c9830e41e823dc009b55592cecb60f77602c2a404f2ecfc7, printed p.8 = PDF p.8, Theorem 12 part 1, and p.9 (proof: 'Sampling π and each block step take O(nM) time; thus approximate sampling takes O(Cn²M log(L/ε)) time')

import Definitions.hex_5b.hex_51.Def_TFIMPhaseDiagram_Classical_sampling

set_option autoImplicit false
open MeasureTheory ProbabilityTheory InformationTheory
open scoped BigOperators
noncomputable section

namespace TFIMPhaseDiagram.Classical
/-- Theorem 12, p.8, part 1 (as used on p.9): exact simulation of t block Glauber steps from π
for some t ≥ 2Cn log(L/ε), within the mixing budget (uniform program). -/
theorem theorem_12_run :
  ∃ (Prun : RAMProgram) (a : ℕ), Admissible Prun ∧ 0 < a ∧
    ∀ (n M : ℕ), 0 < n → 3 ≤ M →
    ∀ (K : Fin n → CycleParameters M) (w : Fin n → Fin M → Field),
    (∀ i, ValidCycle (K i) (w i)) →
    ∀ (J : Matrix (Fin n) (Fin n) ℝ), J.IsSymm →
    ∀ η : ℝ, 0 ≤ η → (∀ i, BoundedCycle η (K i)) →
    ∀ (lam : ℝ), 0 ≤ lam → lam ≤ 1 →
      lam*spectralWidth J*alphaMesh M η < 1 →
      let L := annealingLength J
      let C := 1/(1-lam*spectralWidth J*alphaMesh M η)
      ∀ ε : ℝ, 0 < ε → ε < 1 →
        ∃ t : ℕ, (t : ℝ) ≥ 2*C*n*Real.log ((L : ℝ)/ε) ∧
          SamplesSystem Prun (mixingBudget a n M C L ε) n M (systemInput K w J ++ [lam,ε])
            (systemRun K w J lam (systemBase K w) t) 0 := by sorry
end TFIMPhaseDiagram.Classical
