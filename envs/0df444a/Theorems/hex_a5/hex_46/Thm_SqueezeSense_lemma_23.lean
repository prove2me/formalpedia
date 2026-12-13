-- Prove2me | Theorems.hex_a5.hex_46.Thm_SqueezeSense_lemma_23
-- name    : SqueezeSense.lemma_23
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:38:08.392101+00:00
-- url     : https://prove2.me/theorems/a5463122-08bc-519a-aca2-7fd795166dc5
-- title:
--   Lemma 23 — one Gaussian measurement step is simulated by $\mathcal N[(a\cdot m,b\cdot m),\mathbb 1_2/(2z^2)]$
-- statement:
--   Consider one measurement step of a Gaussian protocol with squeezing bounded by $z\ge1$ on the piecewise-constant signal: a Gaussian state of squeezing at most $z$ is prepared at the integer time $t_{\mathrm{in}}$, the mode evolves with interleaved rotations and displacements, and a Gaussian measurement (with Gaussian seed, or ideal homodyne) is performed at the integer time $t_{\mathrm{out}}=t_{\mathrm{in}}+L$. Let $P_m$ be the outcome law given the signal values $m\in\mathbb R^{L}$ on $[t_{\mathrm{in}},t_{\mathrm{out}})$. Then there are $a,b\in[-1,1]^{L}$ with $a_j^2+b_j^2\le1$ and an algorithm independent of $m$ that maps a sample of
--   $$\mathcal N\Big[\begin{pmatrix}a\cdot m\\ b\cdot m\end{pmatrix},\frac{\mathbb 1_2}{2z^2}\Big]\qquad\text{(H8)}$$
--   to a sample of $P_m$, for every $m$.
--
--   Differences from the source:
--   - reading: single-mode Gaussian states, squeezing-free Gaussian unitaries and Gaussian measurements on the Fock space (App. B, E) → phase-space model: first moment and covariance matrix (vacuum covariance 1) updated by the rules (B20), (B22) and the signal displacement x̂ ↦ x̂ + ∫f (Eq. (2)); outcome laws (B36) for seeded measurements and (B43) for ideal homodyne, a homodyne outcome being recorded as (x, 0) ∈ ℝ²; reason: these rules are exactly what the paper uses for every Gaussian step (App. B, Lemma 23); every prepared state, control and measurement of Definition 11 is representable
--   - encoding: coefficients m_i, i ∈ ℕ+, with the i-th pulse on [i−1, i] → coefficients m i, i ∈ ℕ, with pulse i on [i, i+1]; reason: index shift by one; the same signals
--   - reading: an algorithm independent of m → a Markov kernel κ on ℝ², chosen with (a, b) before m; reason: a randomized post-processing of one sample is a Markov kernel
--   - encoding: t_in, t_out ∈ ℕ with t_out > t_in (a step has positive duration) → t_in : ℕ and an experiment of duration L : ℕ (positive by admissibility); m ranges over whole coefficient sequences, only the bins t_in, …, t_out − 1 entering; reason: the signal outside the window does not affect the step; same instances
-- source:
--   arXiv:2609.38678v1, Lemma 23, p. 49

import Mathlib
import Definitions.hex_f5.hex_b8.Def_SqueezeSense_Basic
import Definitions.hex_13.hex_d4.Def_SqueezeSense_Signal
import Definitions.hex_b0.hex_c0.Def_SqueezeSense_GaussProtocol

open MeasureTheory ProbabilityTheory

namespace SqueezeSense

/-- Lemma 23 (simulating the outcome distribution with a simplified distribution): consider one
measurement step of a Gaussian protocol with squeezing bounded by `z ≥ 1` on the
piecewise-constant signal, prepared at the integer time `t_in` and measured (seeded Gaussian or
ideal homodyne measurement) at the integer time `t_out = t_in + L`. There are rotation coefficients
`a, b ∈ ℝ^L` with `a_j² + b_j² ≤ 1` and a Markov kernel `κ`, both independent of the signal, such
that for every signal `m`, `κ` maps a sample of `N[(a·m, b·m), 1₂/(2z²)]` (`m` restricted to the
bins `t_in, …, t_out - 1`) to a sample of the step's outcome law `P_m`. -/
theorem lemma_23 (z : ℝ) (hz : 1 ≤ z) (tin L : ℕ) (e : GaussExp) (he : e.ValidSq z)
    (hdur : e.dur = L) :
    ∃ (a b : Fin L → ℝ) (κ : ProbabilityTheory.Kernel E2 E2), ProbabilityTheory.IsMarkovKernel κ ∧
      (∀ j, a j ^ 2 + b j ^ 2 ≤ 1) ∧
      ∀ m : ℕ → ℝ,
        (multivariateGaussian (vec2 (∑ j, a j * m (tin + j)) (∑ j, b j * m (tin + j)))
            ((1 / (2 * z ^ 2)) • (1 : Matrix (Fin 2) (Fin 2) ℝ))).bind κ =
          e.outcome tin (stepSig m) := by sorry

end SqueezeSense
