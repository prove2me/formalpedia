-- Prove2me | Theorems.hex_cd.hex_69.Thm_SelectionBiasReg_claim_E_2
-- name    : SelectionBiasReg.claim_E_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:50:22.105575+00:00
-- url     : https://prove2.me/theorems/cd693da5-7261-547e-ad64-2952d22e31d3
-- title:
--   Claim E.2 — the IPW-reweighted noise stays sub-Gaussian
-- statement:
--   Let $\tilde\xi=D\xi/s(X,Y)$ with $\xi$ sub-Gaussian with variance proxy $\sigma^2$. Conditional on $D=1$, $\tilde\xi$ is mean zero and sub-Gaussian with proxy $\sigma^2/\alpha^2$. For every unit vector $u$, $u^\top X\tilde\xi$ is mean zero and sub-Gaussian with proxy $L^2\sigma^2/\alpha^2$.
--
--   Differences from the source:
--   - encoding: Definition 15 (mean zero, $E e^{t\xi}\le e^{\sigma^2t^2/2}$) → Mathlib's `HasSubgaussianMGF` with the mean-zero clauses stated; reason: same notion; integrability of $e^{t\xi}$ is implicit in Definition 15
--   - encoding: conditional on $D=1$; $\|x\|_2\le L$ on $\mathrm{supp}(D^\star)$ → the conditional measure $P[\cdot\mid D=1]$; $\|X\|\le L$ almost surely; reason: same conditions
-- source:
--   Kher, Lee, Mehrotra and Zampetakis, Learning-Enabled Estimation: Tight Characterizations under Sample Selection Biases, arXiv:2609.38608v1, Claim E.2, p. 65

import Mathlib
import Definitions.hex_f3.hex_2b.Def_SelectionBiasReg_Model
import Definitions.hex_ff.hex_e8.Def_SelectionBiasReg_Classical
import Definitions.hex_b7.hex_d4.Def_SelectionBiasReg_IPW

open MeasureTheory ProbabilityTheory

namespace SelectionBiasReg

/-- **Claim E.2** (Kher, Lee, Mehrotra and Zampetakis, arXiv:2609.38608v1, Claim E.2, p. 65). Let
`ξ̃ = D ξ / s(X, Y)`, where `ξ` is sub-Gaussian with variance proxy `σ²`. Then `ξ̃` is sub-Gaussian
with variance proxy `σ²/α²` conditional on `D = 1`. Moreover, for every `u ∈ S^{d−1}`, `u⊤X ξ̃` is
mean zero and sub-Gaussian with variance proxy `L²σ²/α²`.

**Formalization Note.** Definition 15 (sub-Gaussian with variance proxy `σ²`: mean zero and
`E[e^{tξ}] ≤ e^{σ²t²/2}` for all `t`) is Mathlib's `HasSubgaussianMGF ξ σ²` (which includes the
integrability of `e^{tξ}` and implies mean zero); the mean-zero parts are also stated explicitly.
"Conditional on `D = 1`" is the conditional probability measure `P[· | D = 1]`. Hypotheses:
Appendix E's model (`IPWDraw`), standing Assumptions 4–6, Assumption 7 (`ξ` sub-Gaussian with proxy
`σ²`) and Assumption 8 (`‖X‖₂ ≤ L` on the support of `D⋆`, i.e. almost surely). -/
theorem claim_E_2 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {d : ℕ} (X : Ω → Rd d) (ξ U : Ω → ℝ) (s : Rd d → ℝ → ℝ) (β : Rd d) (α σ L : NNReal)
    (hdraw : IPWDraw P X ξ U) (hs : IsSelector s) (h4 : Assumption4 P ξ)
    (h5 : Assumption5 P X) (h6 : Assumption6 s α) (h7 : HasSubgaussianMGF ξ (σ ^ 2) P)
    (h8 : ∀ᵐ ω ∂P, ‖X ω‖ ≤ L) :
    (HasSubgaussianMGF (fun ω => ipwD s β X ξ U ω * ξ ω / s (X ω) (ipwY β X ξ ω)) (σ ^ 2 / α ^ 2)
        (P[|{ω | ipwD s β X ξ U ω = 1}]) ∧
      ∫ ω, ipwD s β X ξ U ω * ξ ω / s (X ω) (ipwY β X ξ ω) ∂(P[|{ω | ipwD s β X ξ U ω = 1}]) = 0) ∧
    ∀ u : Rd d, ‖u‖ = 1 →
      ∫ ω, inner ℝ u (X ω) * (ipwD s β X ξ U ω * ξ ω / s (X ω) (ipwY β X ξ ω)) ∂P = 0 ∧
      HasSubgaussianMGF (fun ω => inner ℝ u (X ω) * (ipwD s β X ξ U ω * ξ ω / s (X ω) (ipwY β X ξ ω)))
        (L ^ 2 * σ ^ 2 / α ^ 2) P := by sorry

end SelectionBiasReg
