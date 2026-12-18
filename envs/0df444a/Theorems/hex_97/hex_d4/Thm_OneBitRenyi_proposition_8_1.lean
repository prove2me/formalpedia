-- Prove2me | Theorems.hex_97.hex_d4.Thm_OneBitRenyi_proposition_8_1
-- name    : OneBitRenyi.proposition_8_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:20:51.795542+00:00
-- url     : https://prove2.me/theorems/97d42e11-9858-5a6b-8368-bdc43b3cd7e5
-- title:
--   Proposition 8.1 — cubic scaling $K=\Omega(\varepsilon^{-3})$ within the purity–rank route
-- statement:
--   Let $r,d\ge2$, $K=2rd$ and $0<\varepsilon<\log2$. Suppose $C\ge\Gamma_{r,d}$ and $D_{r,K,C}\ge\log2-\varepsilon$. Then
--
--   $$
--   r\ge\frac1{2(e^\varepsilon-1)},\qquad K\ge\frac{9r(r-1)}{e^{\varepsilon/2}-1}\qquad(90).
--   $$
--
--   Consequently $K=\Omega(\varepsilon^{-3})$. This is stated with one constant $c>0$: for every $\varepsilon\in(0,\log2)$ and every admissible $(r,d,C)$, $K\ge c\,\varepsilon^{-3}$.
--
--   Differences from the source:
--   - generalization: $K=\Omega(\varepsilon^{-3})$ as $\varepsilon\downarrow0$ → `∃ c > 0, ∀ ε ∈ (0, log 2), ∀ r d ≥ 2, ∀ C ≥ Γ_{r,d}, D_{r,2rd,C} ≥ log 2 − ε → c / ε^3 ≤ 2rd`; reason: a lower bound uniform on $(0,\log2)$ implies the asymptotic one; it holds with $c=9/32$ by (90), since $e^\varepsilon-1\le2\varepsilon$, $e^{\varepsilon/2}-1\le\varepsilon$ and $r(r-1)\ge r^2/2$ on this range
-- source:
--   G. Zhen, C. Zhu, R. Chen, X. Wang, Almost One Bit Violation of Minimum-Output Rényi Entropy Additivity Simultaneously at All Orders, arXiv:2609.18747v1, Proposition 8.1, p. 30

import Mathlib
import Definitions.hex_26.hex_d3.Def_OneBitRenyi_Model
import Definitions.hex_79.hex_3f.Def_OneBitRenyi_Regular

namespace OneBitRenyi

/-- **Proposition 8.1** (cubic scaling within the present route), arXiv:2609.18747v1, p. 30. Let
`r, d ≥ 2`, `K = 2rd`, `0 < ε < log 2`, and suppose `C ≥ Γ_{r,d}` and `D_{r,K,C} ≥ log 2 − ε`. Then
`r ≥ 1/(2(e^ε − 1))` and `K ≥ 9r(r − 1)/(e^{ε/2} − 1)` (90). Consequently `K = Ω(ε⁻³)`, stated with
one constant `c > 0` valid for every `ε ∈ (0, log 2)`: every admissible `(r, d, C)` has
`K ≥ c ε⁻³`. -/
theorem proposition_8_1 :
    (∀ r d : ℕ, 2 ≤ r → 2 ≤ d → ∀ ε : ℝ, 0 < ε → ε < Real.log 2 → ∀ C : ℝ, GammaRD r d ≤ C →
      Real.log 2 - ε ≤ Dcert r (2 * r * d) C →
      1 / (2 * (Real.exp ε - 1)) ≤ (r : ℝ) ∧
      9 * (r : ℝ) * (r - 1) / (Real.exp (ε / 2) - 1) ≤ (2 * r * d : ℝ)) ∧
    (∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → ε < Real.log 2 → ∀ r d : ℕ, 2 ≤ r → 2 ≤ d →
      ∀ C : ℝ, GammaRD r d ≤ C → Real.log 2 - ε ≤ Dcert r (2 * r * d) C →
      c / ε ^ 3 ≤ (2 * r * d : ℝ)) := by sorry

end OneBitRenyi
