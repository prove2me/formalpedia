-- Prove2me | Theorems.hex_a8.hex_ab.Thm_QDriftConc_proposition_3_7
-- name    : QDriftConc.proposition_3_7
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:03:41.386714+00:00
-- url     : https://prove2.me/theorems/a8ab50c3-03cf-5f21-aec5-a65837afa757
-- title:
--   Proposition 3.7 — tightness for $H=\sum_kZ_k$: $\mathbb E\|U-V_N\cdots V_1\|\gtrsim\sqrt{2/\pi}\sqrt{(n-1)(t\lambda)^2/N}$ as $N\to\infty$
-- statement:
--   Let $n\ge1$, $H=\sum_{k=1}^nZ_k$ (Eq. (D1); $\lambda=n$), $t\in\mathbb R$, $U=e^{-itH}$, and let $V_N\cdots V_1$ be the qDRIFT product formula for $H$ (each step picks $k$ uniformly and applies $e^{-i(t\lambda/N)Z_k}$). In the large-$N$ limit
--   $$\mathbb E\|U-V_N\cdots V_1\|\ \ge\ \sqrt{\frac2\pi}\sqrt{\frac{(n-1)(t\lambda)^2}N}-\frac12\,\frac{(n-1)(t\lambda)^2}N,$$
--   in the sense $\liminf_{N\to\infty}\sqrt N\big(\mathbb E\|U-V_N\cdots V_1\|-\mathrm{RHS}(N)\big)\ge0$: for every $\varepsilon>0$, for all sufficiently large $N$, $\sqrt N\big(\mathbb E\|U-V_N\cdots V_1\|-\mathrm{RHS}(N)\big)\ge-\varepsilon$.
--
--   Differences from the source:
--   - reading: 'In the large N limit (CLT) … E‖U − V_N⋯V_1‖ ≥ RHS(N)' → liminf_{N→∞} √N·(E‖U − V_N⋯V_1‖ − RHS(N)) ≥ 0, written as ∀ ε > 0, eventually ≥ −ε; reason: both sides tend to 0; the CLT argument controls the 1/√N scale; the ε-form avoids the real liminf default on unbounded sequences
--   - reading: evolution time t → every real t; reason: the statement is even in t
--   - encoding: Z_k = I ⊗ ⋯ ⊗ Z ⊗ ⋯ ⊗ I and Z_p = Z^{p_1} ⊗ ⋯ ⊗ Z^{p_n} on (ℂ²)^{⊗n} → diagonal matrices on ℂ^{2^n} with entry (−1)^{bit k of i}, resp. (−1)^{⟨bits of i, p⟩}; reason: the tensor products are diagonal in the computational basis with exactly these entries (Eq. (D4)); qubit k is binary digit k
--   - encoding: V_N, …, V_1 i.i.d. copies of the qDRIFT step (Eq. (4)); Pr and E over the N draws → runs ω ∈ (Fin L)^N with probability Π_k p_{ω_k}; Pr and E are the finite sums qdriftProb, qdriftExp/qdriftExpE; reason: this is exactly the product law of N independent draws of Algorithm 0.1
--   - encoding: n-qubit Hilbert space (ℂ²)^{⊗n} → ℂ^{2^n} (Fin (2^n)), n ≥ 1; reason: same space up to the choice of basis order; every quantity is unitarily invariant
-- source:
--   Chen, Huang, Kueng, Tropp, Concentration for random product formulas, arXiv:2008.11751v4, Proposition 3.7 (p. 25)

import Mathlib
import Definitions.hex_d4.hex_8a.Def_QDriftCompiler_Channels
import Definitions.hex_6e.hex_12.Def_QDriftConc_Basic
import Definitions.hex_35.hex_a8.Def_QDriftConc_QDrift
import Definitions.hex_26.hex_aa.Def_QDriftConc_Models

open scoped Matrix ComplexOrder ENNReal
open MeasureTheory QDriftCompiler

namespace QDriftConc

/-- **Proposition 3.7** (p. 25). Let `H = Σ_{k=1}^n Z_k` (Eq. (D1); `λ = n`),
`U = exp(−itH)` and `V_N ⋯ V_1` its qDRIFT product formula. In the large-`N` limit,
`E‖U − V_N ⋯ V_1‖ ≥ √(2/π) √((n − 1)(tλ)²/N) − ½(n − 1)(tλ)²/N`, read at the scale `1/√N` of
the leading term: `liminf_{N→∞} √N · (E‖U − V_N ⋯ V_1‖ − RHS(N)) ≥ 0`, stated as: for every
`ε > 0`, eventually in `N` the scaled difference is at least `−ε`. -/
theorem proposition_3_7 (n : ℕ) (hn : 1 ≤ n) (t : ℝ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in Filter.atTop,
      -ε ≤ Real.sqrt N *
        (qdriftExp (termsD1 n) N (fun ω => opNorm
            (hamEvol (hamiltonian (termsD1 n)) t - qdriftProduct (termsD1 n) t N ω)) -
          (Real.sqrt (2 / Real.pi) * Real.sqrt ((n - 1) * (t * lam (termsD1 n)) ^ 2 / N) -
            1 / 2 * ((n - 1) * (t * lam (termsD1 n)) ^ 2 / N))) := by sorry

end QDriftConc
