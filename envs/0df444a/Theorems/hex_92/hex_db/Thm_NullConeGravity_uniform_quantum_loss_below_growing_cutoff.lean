-- Prove2me | Theorems.hex_92.hex_db.Thm_NullConeGravity_uniform_quantum_loss_below_growing_cutoff
-- name    : NullConeGravity.uniform_quantum_loss_below_growing_cutoff
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-28T00:22:58.931471+00:00
-- url     : https://prove2.me/theorems/92dbda52-3335-450e-9f33-ae3e69c0895f
-- title:
--   A partial quantum resolvent estimate up to a growing focusing cutoff
-- statement:
--   Let $Q_k$ be the fixed-area gravitational clock form at integer focusing cutoff $k$, and let $r_{\alpha,j,k}$ be the finite-cutoff variational resolvent applied to the incoming state $\Omega_\alpha$ at scale $L=j+1$. Use the exact completing-square identity of Eq. (C.12). The incoming family can include every normalized nearby displaced Gaussian of Eq. (C.17).
--
--   For each fixed $\alpha$ and $b>0$, the exact quantum overlap loss tends to zero uniformly over all nonnegative integer cutoffs $k\le \frac12\log(L/b)$. More generally, for every real sequence $\eta_j\to0$ and every $\delta>0$, all sufficiently large $j$ satisfy
--   $$\left|1-\operatorname{Re}\langle\Omega_\alpha,r_{\alpha,j,k}\rangle\right|<\delta
--   \quad\text{for every } k\text{ with } e^k/L\le\eta_j.$$
--   The estimate allows the required $j$ to depend on the displacement. The logarithmic window is the one used in Eqs. (5.15) and (C.16a). The remaining physical step in Eq. (5.16) is control of the additional exact quantum loss when the focusing cutoff rises beyond this window at fixed $L$.
-- source:
--   Venkatesa Chandrasekaran, An algebraic quantization of gravity from the null cone, arXiv:2611.34924v1, §5.1 Eqs. (5.5), (5.7), (5.15) and (5.16) with footnote 18, and Appendix C.2 Eqs. (C.11), (C.12), (C.16a) and (C.17). https://arxiv.org/html/2611.34924v1#A3.E16.1

import Definitions.hex_fd.hex_82.Def_NullConeGravity_cutoffClockForm

open MeasureTheory Set Filter NullConeGravity
open scoped Topology

theorem NullConeGravity.uniform_quantum_loss_below_growing_cutoff
    {Y H U : Type*} [MeasurableSpace Y] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {μ : Measure Y} [IsFiniteMeasure μ] {ε : ℝ}
    (D : FixedAreaClockSector μ ε H) (hε : ε ∈ Icc 0 1) (Ω : U → H)
    (r : U → ℕ → ℕ → D.formDomain)
    (cutoff_resolvent : ∀ (a : U) (j k : ℕ) (y : D.formDomain),
      ‖(y : H) - Ω a‖ ^ 2 + cutoffClockForm D (k : ℝ) y / ((j : ℝ) + 1) =
        (1 - (inner ℂ (Ω a) (r a j k : H)).re) + ‖(y : H) - (r a j k : H)‖ ^ 2 +
          cutoffClockForm D (k : ℝ) (y - r a j k) / ((j : ℝ) + 1)) :
    (∀ (a : U) (η : ℕ → ℝ), Tendsto η atTop (𝓝 0) → ∀ δ : ℝ, 0 < δ →
      ∀ᶠ j : ℕ in atTop, ∀ k : ℕ, Real.exp (k : ℝ) / ((j : ℝ) + 1) ≤ η j →
        |1 - (inner ℂ (Ω a) (r a j k : H)).re| < δ) ∧
    (∀ (a : U) (b : ℝ), 0 < b → ∀ δ : ℝ, 0 < δ →
      ∀ᶠ j : ℕ in atTop, ∀ k : ℕ, (k : ℝ) ≤ Real.log (((j : ℝ) + 1) / b) / 2 →
        |1 - (inner ℂ (Ω a) (r a j k : H)).re| < δ) := by sorry
