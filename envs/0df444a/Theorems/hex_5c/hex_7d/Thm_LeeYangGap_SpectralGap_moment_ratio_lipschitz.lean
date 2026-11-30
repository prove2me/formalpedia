-- Prove2me | Theorems.hex_5c.hex_7d.Thm_LeeYangGap_SpectralGap_moment_ratio_lipschitz
-- name    : LeeYangGap.SpectralGap.moment_ratio_lipschitz
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T03:10:49.509581+00:00
-- url     : https://prove2.me/theorems/5c7d35d8-339b-56b2-b067-1eb9b80c9cf4
-- title:
--   Stability of normalized trace moments
-- statement:
--   Let $P,Q$ be Hermitian with $P,Q\succeq b\,I$ for some $b>0$ and $\|P-Q\|\le\eta$. Let $A,B$ have operator norm at most one and $k,l\ge0$ be integers with $N=k+l$. Then
--   $$\left|\frac{\operatorname{Tr}(A P^k B P^l)}{\operatorname{Tr}P^N}-\frac{\operatorname{Tr}(A Q^k B Q^l)}{\operatorname{Tr}Q^N}\right|\le 2N\,\frac{\eta}{b}.$$
--
--   This replaces the step operator in the moments of Appendix B (Lemma 17, Eqs. (88)-(102)) by a nearby positive operator, combining the tracial Hölder inequality with the trace-ratio estimate of Lemma 14.
-- source:
--   Chaithanya Rayudu, Jun Takahashi, Spectral gap of Lee-Yang Hamiltonians, STOC 2027 submission #575, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/575.pdf, Appendix B, Lemma 17 (Eqs. (88)-(102)) and Lemma 14

import Mathlib
import Definitions.hex_47.hex_9a.Def_LeeYangGap_SpectralGap_LYTools
open scoped BigOperators Matrix Matrix.Norms.L2Operator ComplexOrder
set_option autoImplicit false
noncomputable section

namespace LeeYangGap.SpectralGap

theorem moment_ratio_lipschitz {ι : Type*} [Fintype ι] [DecidableEq ι] (P Q : Operator ι)
    (b η : ℝ) (hb : 0 < b) (hP : (P - (b : ℂ) • 1).PosSemidef) (hQ : (Q - (b : ℂ) • 1).PosSemidef)
    (hη : ‖P - Q‖ ≤ η) (A B : Operator ι) (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1) (k l : ℕ) :
    ‖Matrix.trace (A * P ^ k * B * P ^ l) / Matrix.trace (P ^ (k + l)) -
      Matrix.trace (A * Q ^ k * B * Q ^ l) / Matrix.trace (Q ^ (k + l))‖ ≤
      2 * ((k : ℝ) + l) * (η / b) := by sorry
end LeeYangGap.SpectralGap
