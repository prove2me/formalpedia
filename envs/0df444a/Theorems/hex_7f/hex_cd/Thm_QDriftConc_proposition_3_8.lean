-- Prove2me | Theorems.hex_7f.hex_cd.Thm_QDriftConc_proposition_3_8
-- name    : QDriftConc.proposition_3_8
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:03:16.52331+00:00
-- url     : https://prove2.me/theorems/7fcd017a-4033-5a5c-931e-ce6edf6b8d24
-- title:
--   Proposition 3.8 — tightness for $H=\sum_{p\in\{0,1\}^n}Z_p$: $\mathbb E\|U-V_N\cdots V_1\|\gtrsim\frac12\sqrt{n(t\lambda)^2/N}$ as $N\to\infty$
-- statement:
--   Let $n\ge1$, $H=\sum_{p\in\{0,1\}^n}Z_p$ with $Z_p=Z^{p_1}\otimes\cdots\otimes Z^{p_n}$, $Z^0=I$ (Eq. (D3); $\lambda=2^n$), $t\in\mathbb R$, $U=e^{-itH}$, and let $V_N\cdots V_1$ be the qDRIFT product formula for $H$ (each step picks $p$ uniformly and applies $e^{-i(t\lambda/N)Z_p}$). In the large-$N$ limit
--   $$\mathbb E\|U-V_N\cdots V_1\|\ \ge\ \frac12\sqrt{\frac{n(t\lambda)^2}{N}}-2\Big(n+\frac12\Big)\frac{(t\lambda)^2}{N},$$
--   in the sense $\liminf_{N\to\infty}\sqrt N\big(\mathbb E\|U-V_N\cdots V_1\|-\mathrm{RHS}(N)\big)\ge0$: for every $\varepsilon>0$, for all sufficiently large $N$, $\sqrt N\big(\mathbb E\|U-V_N\cdots V_1\|-\mathrm{RHS}(N)\big)\ge-\varepsilon$.
--
--   Differences from the source:
--   - reading: 'In the large N limit (CLT) … E‖U − V_N⋯V_1‖ ≥ RHS(N)' → liminf_{N→∞} √N·(E‖U − V_N⋯V_1‖ − RHS(N)) ≥ 0, written as ∀ ε > 0, eventually ≥ −ε; reason: both sides tend to 0; the CLT argument controls the 1/√N scale; the ε-form avoids the real liminf default on unbounded sequences
--   - reading: the n-qubit Hamiltonian (D3), any n → every n ≥ 1; reason: the paper checks its constant only for n ≥ 3 (p. 27); for n = 1, 2 the limit is ≥ √(2/π)|t|λ ≥ ½√n|t|λ, so the statement is kept for all n
--   - reading: evolution time t → every real t; reason: the statement is even in t
--   - encoding: Z_k = I ⊗ ⋯ ⊗ Z ⊗ ⋯ ⊗ I and Z_p = Z^{p_1} ⊗ ⋯ ⊗ Z^{p_n} on (ℂ²)^{⊗n} → diagonal matrices on ℂ^{2^n} with entry (−1)^{bit k of i}, resp. (−1)^{⟨bits of i, p⟩}; reason: the tensor products are diagonal in the computational basis with exactly these entries (Eq. (D4)); qubit k is binary digit k
--   - encoding: V_N, …, V_1 i.i.d. copies of the qDRIFT step (Eq. (4)); Pr and E over the N draws → runs ω ∈ (Fin L)^N with probability Π_k p_{ω_k}; Pr and E are the finite sums qdriftProb, qdriftExp/qdriftExpE; reason: this is exactly the product law of N independent draws of Algorithm 0.1
--   - encoding: n-qubit Hilbert space (ℂ²)^{⊗n} → ℂ^{2^n} (Fin (2^n)), n ≥ 1; reason: same space up to the choice of basis order; every quantity is unitarily invariant
-- source:
--   Chen, Huang, Kueng, Tropp, Concentration for random product formulas, arXiv:2008.11751v4, Proposition 3.8 (p. 26)

import Mathlib
import Definitions.hex_d4.hex_8a.Def_QDriftCompiler_Channels
import Definitions.hex_6e.hex_12.Def_QDriftConc_Basic
import Definitions.hex_35.hex_a8.Def_QDriftConc_QDrift
import Definitions.hex_26.hex_aa.Def_QDriftConc_Models

open scoped Matrix ComplexOrder ENNReal
open MeasureTheory QDriftCompiler

namespace QDriftConc

/-- **Proposition 3.8** (p. 26). Let `H = Σ_{p ∈ {0,1}^n} Z_p` (Eq. (D3); `λ = 2^n`),
`U = exp(−itH)` and `V_N ⋯ V_1` its qDRIFT product formula. In the large-`N` limit,
`E‖U − V_N ⋯ V_1‖ ≥ ½ √(n(tλ)²/N) − 2(n + ½)(tλ)²/N`, read at the scale `1/√N` of the leading
term: `liminf_{N→∞} √N · (E‖U − V_N ⋯ V_1‖ − [½ √(n(tλ)²/N) − 2(n + ½)(tλ)²/N]) ≥ 0`, stated
as: for every `ε > 0`, eventually in `N` the scaled difference is at least `−ε`. -/
theorem proposition_3_8 (n : ℕ) (hn : 1 ≤ n) (t : ℝ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in Filter.atTop,
      -ε ≤ Real.sqrt N *
        (qdriftExp (termsD3 n) N (fun ω => opNorm
            (hamEvol (hamiltonian (termsD3 n)) t - qdriftProduct (termsD3 n) t N ω)) -
          (1 / 2 * Real.sqrt (n * (t * lam (termsD3 n)) ^ 2 / N) -
            2 * (n + 1 / 2) * (t * lam (termsD3 n)) ^ 2 / N)) := by sorry

end QDriftConc
