-- Prove2me | Theorems.hex_54.hex_24.Thm_ShortPathDequant_proposition_4_4
-- name    : ShortPathDequant.proposition_4_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:22:11.413945+00:00
-- url     : https://prove2.me/theorems/54248a0d-c875-53b6-be88-4e88a6cd4cc7
-- title:
--   McDiarmid threshold-set bound $|T_\eta|\le2^{(1-\gamma_\eta)n}$
-- statement:
--   For every weighted MAX-$k$-CSP instance with at least one constraint and every $\eta\in(0,1)$,
--   $$|T_\eta|\ \le\ 2^{(1-\gamma_\eta)n},\qquad\gamma_\eta=\frac{2(1-\eta)^2}{\ln2}\cdot\frac1{\Lambda_{\max}^2D}\Bigl(\frac{|H_{\min}|}{\Sigma}\Bigr)^2.$$
--
--   The threshold exponent is derived from the instance itself: its regularity $D$ and its normalized optimum $|H_{\min}|/\Sigma$.
--
--   Differences from the source:
--   - encoding: every weighted MAX-k-CSP instance → instances with m ≥ 1 constraints; reason: Σ, D, Λ_max and θ_η are undefined (0/0, empty maximum) when m = 0; the condition only excludes these undefined cases
-- source:
--   Le Gall and Tamaki, Dequantizing Short-Path Quantum Algorithms, arXiv:2604.12131v1, Proposition 4.4, p. 20 (PDF 22)

import Mathlib
import Definitions.hex_dc.hex_01.Def_ShortPathDequant_Basic
import Definitions.hex_c5.hex_0b.Def_ShortPathDequant_Framework
import Definitions.hex_03.hex_d0.Def_ShortPathDequant_CSP

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace ShortPathDequant

/-- **Proposition 4.4** (McDiarmid threshold-set bound), arXiv:2604.12131v1, p. 20 (PDF 22):
for every weighted MAX-k-CSP instance with `m ≥ 1` constraints on `n` variables and every
`η ∈ (0, 1)`, `|T_η| ≤ 2^{(1−γ_η)n}` with
`γ_η = (2(1 − η)²/ln 2) · (1/(Λ_max² D)) · (|H_min|/Σ)²`. -/
theorem proposition_4_4 {n k : ℕ} (I : WCSP n k) (hm : 0 < I.m) (η : ℝ) (hη0 : 0 < η)
    (hη1 : η < 1) :
    ((thresholdSet I.H η).card : ℝ) ≤ 2 ^ ((1 - I.gamma η) * n) := by sorry

end ShortPathDequant
