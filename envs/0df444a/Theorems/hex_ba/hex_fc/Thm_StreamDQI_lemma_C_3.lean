-- Prove2me | Theorems.hex_ba.hex_fc.Thm_StreamDQI_lemma_C_3
-- name    : StreamDQI.lemma_C_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:38:06.936623+00:00
-- url     : https://prove2.me/theorems/bafc86c9-a46c-5ba8-b797-dcc9ff01307e
-- title:
--   Lemma C.3 (p. 39): weighted-partition growth, mean and retained-fraction estimates
-- statement:
--   Let $R\ge2$ be an integer and $a>1$; $H=\ln(eR)$, $m=\lceil RH^2\rceil$, $W=\lfloor aRm/H\rfloor$. Then (C.4) $\Lambda_R(W+bm)\le(eR)^{b/a}\Lambda_R(W)$ for every integer $b\ge0$; (C.5) for $V$ uniform on the vectors counted by $\Lambda_R(W)$, $\mathbb E|V|\le am+m/(2H)$; (C.6) for every $a_+>a$, $T_{a,a_+}=\{v\in\mathbb Z_{\ge0}^{R-1}:\omega(v)\le W,|v|\le\lceil a_+m\rceil\}$ has $|T_{a,a_+}|\ge\frac{a_+-a-(2H)^{-1}}{a_+}\Lambda_R(W)$.
--
--   Differences from the source:
--   - encoding: E|V| for V uniform on the vectors counted by Λ_R(W) → the average of |v| over the finite set lambdaSet R W; reason: definition of the uniform expectation
-- source:
--   arXiv:2610.01902v2, Lemma C.3, p. 39

import Mathlib
import Definitions.hex_65.hex_90.Def_StreamDQI_Interpolation

set_option autoImplicit false

namespace StreamDQI

/-- **Lemma C.3** (weighted-partition estimates; arXiv:2610.01902v2, p. 39). Let `R ≥ 2` be an
integer and `a > 1`; put `H = ln(eR)`, `m = ⌈R H²⌉`, `W = ⌊a R m / H⌋`. Then
(C.4) `Λ_R(W + b m) ≤ (eR)^{b/a} Λ_R(W)` for every integer `b ≥ 0`;
(C.5) if `V` is uniform on the vectors counted by `Λ_R(W)`, then `E|V| ≤ a m + m/(2H)`;
(C.6) for every `a₊ > a`, `T_{a,a₊} = {v ∈ ℤ_{≥0}^{R−1} : ω(v) ≤ W, |v| ≤ ⌈a₊ m⌉}` satisfies
`|T_{a,a₊}| ≥ ((a₊ − a − (2H)^{−1})/a₊) Λ_R(W)` (the bound variable `aPlus` is `a₊`). -/
theorem lemma_C_3 (R : ℕ) (hR : 2 ≤ R) (a : ℝ) (ha : 1 < a) :
    let H : ℝ := Real.log (Real.exp 1 * R)
    let m : ℕ := ⌈(R : ℝ) * H ^ 2⌉₊
    let W : ℕ := ⌊a * R * m / H⌋₊
    (∀ b : ℕ, (LambdaR R ((W : ℤ) + b * m) : ℝ) ≤
      (Real.exp 1 * R) ^ ((b : ℝ) / a) * (LambdaR R W : ℝ)) ∧
    ((∑ v ∈ lambdaSet R W, (absV v : ℝ)) / ((lambdaSet R W).card : ℝ) ≤
      a * m + m / (2 * H)) ∧
    (∀ aPlus : ℝ, a < aPlus →
      ((aPlus - a - (2 * H)⁻¹) / aPlus) * (LambdaR R W : ℝ) ≤
        (((lambdaSet R W).filter fun v => absV v ≤ ⌈aPlus * m⌉₊).card : ℝ)) := by sorry

end StreamDQI
