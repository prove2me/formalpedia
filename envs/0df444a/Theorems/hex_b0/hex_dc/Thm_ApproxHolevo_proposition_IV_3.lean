-- Prove2me | Theorems.hex_b0.hex_dc.Thm_ApproxHolevo_proposition_IV_3
-- name    : ApproxHolevo.proposition_IV_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:16:33.279585+00:00
-- url     : https://prove2.me/theorems/b0dce255-f9bf-5a0e-9b4f-6692809427b8
-- title:
--   Proposition IV.3 (corrected: removable $0/0$ at $p=2\sqrt2-2$): $\mathrm{EB}(\mathcal A_p)\ge\frac{1-p}{2\sqrt{1-p}+p}\ge\frac{1-p}2$
-- statement:
--   For the amplitude damping channel $\mathcal A_p$ with $p\in[0,1]$,
--   $$\mathrm{EB}(\mathcal A_p)\ge\frac{(1-p)(2\sqrt{1-p}-p)}{4(1-p)-p^2}\ge\frac{1-p}2 .$$
--   Since $4(1-p)-p^2=(2\sqrt{1-p}-p)(2\sqrt{1-p}+p)$, the middle term is $f(p)=\frac{1-p}{2\sqrt{1-p}+p}$; the Lean statement asserts $f(p)\le\mathrm{EB}(\mathcal A_p)$, $\frac{1-p}2\le f(p)$, and that the printed fraction equals $f(p)$ wherever $4(1-p)-p^2\ne0$.
--
--   Differences from the source:
--   - correction: (1 − p)(2√(1 − p) − p)/(4(1 − p) − p²), which is 0/0 at p = 2√2 − 2 ∈ [0,1] → its continuous extension f(p) = (1 − p)/(2√(1 − p) + p), plus the clause that the printed fraction equals f(p) where 4(1 − p) − p² ≠ 0; reason: 4(1 − p) − p² = (2√(1 − p) − p)(2√(1 − p) + p); the proof (p. 21) obtains f(p) as the value of a feasible point for every p; with x/0 = 0 the printed chain would read 0 ≥ (1 − p)/2 > 0 at p = 2√2 − 2, which is false
--   - encoding: EB(A_p), the smallest ε ∈ [0,1] with min_{M ∈ E} ½‖A_p − M‖⋄ ≤ ε → sInf {ε ∈ [0,1] | ∃ entanglement-breaking channel M within ε}; reason: the set contains 1, so the infimum is the smallest such ε
--   - encoding: ‖Φ‖⋄ = max over X_{A′A} of ‖(id ⊗ Φ)X‖₁/‖X‖₁ → real sSup of the ratios over nonzero X with reference A′ = A, unhalved; reason: for a linear map the ratios are bounded and the maximum is attained
-- source:
--   F. Leditzky, E. Kaur, N. Datta, M. M. Wilde, arXiv:1709.01111v3, Proposition IV.3, p. 13

import Definitions.hex_3c.hex_ca.Def_ApproxHolevo_Channels
import Definitions.hex_5a.hex_c8.Def_ApproxHolevo_EBHadamard
import Definitions.hex_5f.hex_a5.Def_ApproxHolevo_QubitChannels

set_option autoImplicit false

namespace ApproxHolevo

open Matrix MeasureTheory
open scoped ComplexOrder

/-- **Proposition IV.3** (corrected at the removable `0/0`), arXiv:1709.01111v3, p. 13. For the
amplitude damping channel `A_p`, `p ∈ [0, 1]`,
`EB(A_p) ≥ (1 − p)(2√(1 − p) − p)/(4(1 − p) − p²) ≥ (1 − p)/2`. The middle term is written as its
continuous extension `f(p) = (1 − p)/(2√(1 − p) + p)`, which equals the printed fraction wherever
`4(1 − p) − p² ≠ 0` (third conjunct); at `p = 2√2 − 2` the printed fraction is `0/0`. -/
theorem proposition_IV_3 (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (1 - p) / (2 * Real.sqrt (1 - p) + p) ≤ ebParam (ampDamp p) ∧
    (1 - p) / 2 ≤ (1 - p) / (2 * Real.sqrt (1 - p) + p) ∧
    (4 * (1 - p) - p ^ 2 ≠ 0 →
      (1 - p) * (2 * Real.sqrt (1 - p) - p) / (4 * (1 - p) - p ^ 2) =
        (1 - p) / (2 * Real.sqrt (1 - p) + p)) := by sorry

end ApproxHolevo
