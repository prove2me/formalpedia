-- Prove2me | Theorems.hex_57.hex_33.Thm_TwoWayCVQKD_rateDR_het2_limit
-- name    : TwoWayCVQKD.rateDR_het2_limit
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-11-04T06:51:24.002198+00:00
-- url     : https://prove2.me/theorems/5733709b-5e0f-49f0-b48a-7e9e0ab80527
-- title:
--   Eq. (73): asymptotic rate $R^{\blacktriangleright}[Het^2]$
-- statement:
--   Fix a one-mode Gaussian attack with transmission $T\in(0,1)$ and EPR variance $W\ge1$ in each cloner, and let $R$ be the rate computed from the two-way model at modulation $V$ with $\bar V=V-1$. Then, as $V\to\infty$,
--   $$
--   R^{\blacktriangleright}[Het^2]\ \longrightarrow\ \log\frac{2T(1+T)}{e(1-T)[1+T^2+(1-T^2)W]}-g(W),
--   $$
--   where $g$ is the entropy function of Eq. (3). The zero of this rate is the DR threshold of $Het^2$ in Fig. 2.
--
--   Differences from the source:
--   - encoding: the von Neumann entropy of a Gaussian density operator and the entropy of Eve's state conditioned on a classical variable → the covariance-matrix formulas: sum of g over the symplectic spectrum (Eq. (2)), Schur complement conditioning, one half of a log determinant for Shannon entropies; reason: the paper computes every entropy by exactly these formulas; Eq. (2) itself is its cited result [35]
--   - encoding: log in bits or nats → natural logarithm; reason: the paper allows either unit (p.6), and a rate in bits is the rate in nats divided by ln 2
--   - encoding: asymptotic value for V ≫ 1 → Tendsto as V → ∞ along atTop on ℝ; reason: the paper's limit of large modulation (V → +∞) in Figs. 2–3
--   - encoding: T ≠ 0, 1 → 0 < T and T < 1, with 1 ≤ W; reason: T is a beam-splitter transmission and W an EPR variance; W = 1 is pure loss
-- source:
--   Pirandola, Mancini, Lloyd, Braunstein, Continuous Variable Quantum Cryptography using Two-Way Quantum Communication, arXiv:quant-ph/0611167v3, Eq. (73), p.9

import Mathlib
import Definitions.hex_0b.hex_8e.Def_TwoWayCVQKD_rateDR
import Definitions.hex_1b.hex_34.Def_QAlgorithms_Papers_Independent_Information100_P49
open QAlgorithms.Papers.Independent.Information100.P49 (symplecticEntropy)
open Filter
open scoped Topology

namespace TwoWayCVQKD

/-- Pirandola, Mancini, Lloyd, Braunstein, arXiv:quant-ph/0611167v3, Eq. (73), p.9: the asymptotic rate
`R▶[Het²]` for `T ≠ 0, 1` and `V ≫ 1`.

**Formalization Note** The rate is computed from the model at each `V`; the limit is `V → ∞`. -/
theorem rateDR_het2_limit (T W : ℝ) (hT0 : 0 < T) (hT1 : T < 1) (hW : 1 ≤ W) :
    Tendsto (fun V : ℝ => rateDR .het2 V T W) atTop
      (𝓝 (Real.log (2 * T * (1 + T) /
        (Real.exp 1 * (1 - T) * (1 + T ^ 2 + (1 - T ^ 2) * W))) - symplecticEntropy W)) := by sorry

end TwoWayCVQKD
