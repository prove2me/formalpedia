-- Prove2me | Theorems.hex_61.hex_d7.Thm_UFThreshold_theorem_3
-- name    : UFThreshold.theorem_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T10:10:21.994268+00:00
-- url     : https://prove2.me/theorems/61d7b7fe-9a24-5277-9d4c-a6310a6363b4
-- title:
--   Theorem 3 — threshold theorem for the union-find decoder (corrected: detector indexing, final-readout detectors)
-- statement:
--   For the $[[d^2,1,d]]$ rotated surface code memory experiment (logical $|0\rangle_L$, $d$ rounds of the syndrome extraction circuit of Supplementary Information S1, final $Z$ readout) under the circuit-level local stochastic Pauli error model, there are constants $p_{\mathrm{th}}>0$, $\eta>0$, $c>0$ and $d_0$, independent of $d$, of $p$ and of the error distribution, such that the following hold.
--
--   1. For every $d\ge d_0$, every physical error rate $0\le p<p_{\mathrm{th}}$ and every local stochastic Pauli error distribution of rate $p$, the probability $p_L$ that the UF decoder's corrected logical $Z$ outcome is wrong satisfies
--
--   $$
--   p_L\le\Big(\frac{p}{p_{\mathrm{th}}}\Big)^{c\,d^{\eta}/\log\log d}. \tag{1}
--   $$
--
--   2. For every fixed $0\le p<p_{\mathrm{th}}$, $p_L\to0$ as $d\to\infty$, uniformly over the local stochastic Pauli error distributions of rate $p$.
--
--   Here the UF decoder runs on the $X$-error detector graph, and the erasure step may return any admissible correction; all of them must give the right logical outcome.
--
--   This is the main result of the paper: the union-find decoder has a positive threshold, with an effective distance $d^\eta/\log\log d$ that grows faster than any power of $\log d$.
--
--   Differences from the source:
--   - reading: Ω(·) in the exponent → ∃ c > 0 and d₀ with exponent c·(…) for every d ≥ d₀, c and d₀ independent of p and of the distribution; reason: uniformity is available because p_th is existential: the polynomial prefactor of the proof is absorbed by shrinking p_th
--   - reading: 'the circuit-level local stochastic error model' with rate p → every distribution of fault configurations with P[F ⊇ S] ≤ p^{|S|} for every finite set S of locations; the bound holds for all of them; reason: the model is a class of distributions (p. 2-3); locations include every gate and every idle qubit-step
--   - reading: 'the [[d^2,1,d]] rotated surface code' with 'the syndrome extraction circuit' → the S1 circuit, d rounds and a final Z readout, every d ≥ d₀ (odd and even); reason: the paper's concrete instance (Supplementary S1); even d by the rotated layout (p. 15)
--   - correction: detectors (S12): m̂_{f,i} := m_{f,0} if i = 0, m_{f,i−1} + m_{f,i} if i > 0, i ∈ [d] = {1,…,d}; no detector from the final readout → first-round detector m̂_{f,1} = m_{f,1}, and for every Z face a final-readout detector (parity of the face's final data outcomes) ⊕ m_{f,d}; reason: index typo (i ∈ [d] never equals 0); the memory experiment measures all data qubits at the end (p. 2), and without the final detectors a single data X error after round d flips the logical outcome undetected, so p_L ≥ Ω(p)
--   - encoding: data qubits (x, y) ∈ {1,…,d}^2, faces (S2) for odd d → data qubits {0,…,d−1}^2, faces by the rotated rule (corner (x,y) ∈ {−1,…,d−1}^2, X iff x+y odd), all d; reason: (S2) and (S5) use 0-based coordinates (digons D_y(0,2i), r_f = (−1/2, 2i+1/2)); for odd d the rule gives exactly (S2)-(S4), and the paper extends all arguments to even d (p. 15)
--   - encoding: p_L, a probability → outer measure of the failure event under the PMF, compared with ENNReal.ofReal of the bound; log natural; reason: Lean convention; natural log as on p. 9
--   - generalization: an erasure decoder [51] applied to each valid UF cluster → every admissible correction (fully grown edges of the final clusters whose odd non-boundary vertices in each cluster are its active detectors) must predict the logical flip; non-termination counts as failure; reason: the paper's argument uses only these properties of the erasure decoder, so the bound for all of them specializes to any particular erasure decoder
-- source:
--   Yoshida, Lake, Yamasaki, Proof of a finite threshold for the union-find decoder, arXiv:2602.20238v2, Theorem 3, p. 3

import Mathlib
import Definitions.hex_63.hex_b3.Def_UFThreshold_DetectorGraph

namespace UFThreshold

/-- Theorem 3 (arXiv:2602.20238v2, p. 3), threshold theorem for the UF decoder: there are
constants `p_th > 0`, `η > 0`, `c > 0` and `d₀`, independent of `d`, `p` and the noise, such that for
every distance `d ≥ d₀`, every physical rate `0 ≤ p < p_th` and every circuit-level local
stochastic Pauli error model of rate `p` on the S1 memory experiment, the UF decoder's logical
error rate satisfies `p_L ≤ (p/p_th)^{c d^η / log log d}`; and `p_L → 0` as `d → ∞`, uniformly in
the noise, for every fixed `p < p_th` (1). -/
theorem theorem_3 :
    ∃ pth η c : ℝ, 0 < pth ∧ 0 < η ∧ 0 < c ∧ ∃ d₀ : ℕ,
      (∀ d : ℕ, d₀ ≤ d → ∀ p : ℝ, 0 ≤ p → p < pth →
        ∀ μ : PMF (Config d), IsLocalStochastic μ p →
          ufLogicalErrorRate μ ≤
            ENNReal.ofReal ((p / pth) ^ (c * (d : ℝ) ^ η / Real.log (Real.log d)))) ∧
      (∀ p : ℝ, 0 ≤ p → p < pth → ∀ ε : ℝ, 0 < ε → ∃ D : ℕ, ∀ d : ℕ, D ≤ d →
        ∀ μ : PMF (Config d), IsLocalStochastic μ p →
          ufLogicalErrorRate μ ≤ ENNReal.ofReal ε) := by sorry

end UFThreshold
