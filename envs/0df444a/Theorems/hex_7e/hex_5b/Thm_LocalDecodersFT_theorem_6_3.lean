-- Prove2me | Theorems.hex_7e.hex_5b.Thm_LocalDecodersFT_theorem_6_3
-- name    : LocalDecodersFT.theorem_6_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:44:28.431794+00:00
-- url     : https://prove2.me/theorems/7e5bd563-e6aa-51c6-a72d-bf6867cc077d
-- title:
--   Theorem 6.3 — polyloglog-overhead stretched-exponential lifetime
-- statement:
--   There exist constants $p^*,c,c_r,C',a',\alpha,\zeta>0$, a positive integer $t_0$, sparsity parameters $(\beta,\gamma,n)$ satisfying (2.2) and positive integers $q,q_s$ such that the following holds for all four streaming decoders (clock period $q$, splitting period $q_s$, timers $t_k=t_0n^k$). Let $L$ be any system size, let the spacetime faults have any $p$-bounded law with $0<p<p^*/2$, and let $K$ be any number of slices with
--   $$K\le k_L\quad\text{and}\quad n^K\ge a'\Big(\frac{\log L}{\log(p^*/p)}\Big)^{1/\zeta}.$$
--   Start from the all-0 state, run $T$ rounds, and perform destructive readout followed by cleanout with constant $c_r$. Then for every $T\ge1$
--   $$\mathbb P[\text{logical failure by time }T]\le T\,C'\exp(-cL^\alpha).$$
--
--   Hence $K=O(\log\log L)$ slices, and so $\operatorname{poly}(\log\log L)$ classical bits per site, suffice.
--
--   Differences from the source:
--   - reading: k_L: the smallest k such that a single-cluster history of initial diameter w_k can expand to support a logical operator or prevent termination → the smallest k such that some single-cluster history of diameter ≤ w_k, run alone with k+1 slices (slice k the back wall) and read out, still holds a defect after cleanout or has an activity region whose spatial projection contains the support of a non-trivial X-logical; reason: the paper's definition is informal (p. 58); this is the reading the proof of Theorem 6.1 uses (single-cluster runs with slice k as back wall)
--   - encoding: p-bounded Pauli noise on data qubits → p-bounded bit-flip (X) faults on data qubits; reason: only the X part of the noise affects Z readout, and the X part of p-bounded Pauli noise is p-bounded
--   - reading: logical failure: defects remain after cleanout, or correction and accumulated error differ by a non-trivial logical operator → defects remain after ⌈c_r L⌉ cleanout steps, or correction + E_T is not an X-type stabilizer; reason: with no defects left the residual has trivial syndrome, so not being a stabilizer means being a non-trivial logical
--   - reading: the four decoders on systems of linear size L (open chain and surface patch not drawn) → the ring ℤ_L, the chain of L qubits with checks at 1, …, L−1, the L × L torus, and the unrotated L × L surface patch condensing at ±x; reason: the geometries of Sections 4.3, 5.3 and footnote 11; toric messages grow at c ∈ {0,1} and defects move at c = 0 as printed for Section 6.2
--   - encoding: log → the natural logarithm Real.log; reason: the ratio log L / log(p*/p) does not depend on the base
-- source:
--   Selub, Bhardwaj, Lake, Local decoders for fault-tolerant quantum computation and translation-invariant stabilizer codes, arXiv:2609.11457v2, Theorem 6.3, p. 61

import Mathlib
import Definitions.hex_6d.hex_1f.Def_LocalDecodersFT_Streaming

namespace LocalDecodersFT

/-- Theorem 6.3 (polyloglog-overhead stretched-exponential lifetime; arXiv:2609.11457v2, p. 61).
There exist constants `p*, c, c_r, C', a', α, ζ > 0`, a positive integer `t₀`, sparsity parameters
`(β, γ, n)` satisfying (2.2) and positive integers `q, q_s` such that, for all four streaming
decoders (clock period `q`, splitting period `q_s`, timers `t_k = t₀ n^k`), every system size `L`,
every `p`-bounded law of the spacetime faults with `0 < p < p*/2`, every number of slices `K` with
`K ≤ k_L` and `n^K ≥ a' (log L / log(p*/p))^{1/ζ}`, cleanout constant `c_r`, all-0 initial state,
`T` rounds and destructive (transversal) readout: `P[logical failure by time T] ≤ T C' exp(−c L^α)`
for every `T ≥ 1`. -/
theorem theorem_6_3 :
    ∃ (pstar c cr C' a' α ζ : ℝ) (t0 : ℕ) (β γ : ℝ) (n q qs : ℕ),
      0 < pstar ∧ 0 < c ∧ 0 < cr ∧ 0 < C' ∧ 0 < a' ∧ 0 < α ∧ 0 < ζ ∧ 0 < t0 ∧
      SparsityParams β γ n ∧ 0 < q ∧ 0 < qs ∧
      ∀ (w : Which) (L : ℕ) [NeZero L] (p : ℝ), 0 < p → p < pstar / 2 →
        ∀ μ : MeasureTheory.Measure ((streamingDecoder w L q qs t0 n).Loc → Bool),
          IsPBounded μ p →
          ∀ K : ℕ, (K : ℕ∞) ≤ (streamingDecoder w L q qs t0 n).cutoff cr L β n →
            a' * (Real.log L / Real.log (pstar / p)) ^ (1 / ζ) ≤ (n : ℝ) ^ K →
            ∀ T : ℕ, 1 ≤ T →
              μ {ω | (streamingDecoder w L q qs t0 n).Fail K cr L T ω} ≤
                ENNReal.ofReal (T * C' * Real.exp (-c * (L : ℝ) ^ α)) := by sorry

end LocalDecodersFT
