-- Prove2me | Theorems.hex_95.hex_97.Thm_DownstreamSwap_lemma_8
-- name    : DownstreamSwap.lemma_8
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T21:26:55.754604+00:00
-- url     : https://prove2.me/theorems/95970b03-a2cd-576e-a7c5-2105eb7f2878
-- title:
--   Lemma 8 — on the simplex some agent with at most $2T$ actions has swap regret $K_2/2$; hence $\frac1{2d}(\mathrm{ECE}/T)^2\le\mathrm{MDSR}(2T)/T$
-- statement:
--   Let $d\ge1$, $T\ge1$ and $\Delta_d=\{y\in\mathbb R^d_{\ge0}:\sum_iy_i=1\}$. For every transcript $\pi_T$ in $\Delta_d$: (a) there is an agent with $m$ actions, $1\le m\le2T$, and a utility $u:[m]\times\Delta_d\to[0,1]$ affine in the outcome with $\mathrm{DSR}_{\pi_T}(u)=K_2(\pi_T)/2$; (b)
--   $$\frac1{2d}\Big(\frac{\mathrm{ECE}(\pi_T)}{T}\Big)^2\le\frac12\,\frac{K_2(\pi_T)}{T}\le\frac{\mathrm{MDSR}_{\pi_T}(2T)}{T}.$$
--
--   Differences from the source:
--   - encoding: a downstream agent with at most 2T actions → m actions Fin m with 1 ≤ m ≤ 2T in their usual order and a utility on Δ_d affine in the outcome with values in [0,1]; T ≥ 1, d ≥ 1; reason: an agent is a utility together with its tie-breaking order and has at least one action; the lemma asserts that one exists; Δ_d ⊂ R^d needs d ≥ 1 to be nonempty
-- source:
--   Rivkin et al., Improved Multi-Dimensional Forecasting for Swap Regret, arXiv:2606.29533v1, Lemma 8, p. 17

import Mathlib
import Definitions.hex_51.hex_6e.Def_DownstreamSwap_Model
import Definitions.hex_1e.hex_f6.Def_DownstreamSwap_Calibration

namespace DownstreamSwap

/-- **Lemma 8** (Rivkin et al., Improved Multi-Dimensional Forecasting for Swap Regret,
arXiv:2606.29533v1, Lemma 8, p. 17). Consider the prediction space
`C = Δ_d = {y ∈ ℝ^d_{≥0} | ∑_i y_i = 1}`. For any transcript `π_T = (ŷ_{1:T}, y_{1:T})` there
exists a downstream agent with at most `2T` actions with swap regret exactly `K2/2`. Consequently,
`(1/(2d))(ECE(π_T)/T)² ≤ (1/2)(K2(π_T)/T) ≤ MDSR_{π_T}(2T)/T`.

**Formalization Note.**
* `Δ_d` is `stdSimplex ℝ (Fin d)`; `d ≥ 1`; `T ≥ 1` rounds (`NeZero T`), needed for an agent
  with at least one and at most `2T` actions to exist.
* (a) The agent has `m` actions `Fin m`, `1 ≤ m ≤ 2T`, in their usual order (an agent is a utility
  together with its tie-breaking order; the lemma asserts that some agent exists), and a utility
  affine in the outcome with values in `[0,1]` on `Δ_d`; its downstream swap regret is `K2/2`.
* (b) Both inequalities of the chain are stated; `MDSR(2T)` is over agents with actions `Fin (2T)`.
-/
theorem lemma_8 (d T : ℕ) (hd : 1 ≤ d) [NeZero T] (π : Fin T → (Fin d → ℝ) × (Fin d → ℝ))
    (hπ : ∀ t, (π t).1 ∈ stdSimplex ℝ (Fin d) ∧ (π t).2 ∈ stdSimplex ℝ (Fin d)) :
    (∃ (m : ℕ) (_ : NeZero m), m ≤ 2 * T ∧ ∃ u : Fin m → (Fin d → ℝ) → ℝ,
        IsUtility (stdSimplex ℝ (Fin d)) u ∧ dsr π u = k2 π / 2) ∧
      (1 / (2 * (d : ℝ)) * (ece π / T) ^ 2 ≤ 1 / 2 * (k2 π / T) ∧
        1 / 2 * (k2 π / T) ≤ mdsr (stdSimplex ℝ (Fin d)) (2 * T) π / T) := by sorry

end DownstreamSwap
