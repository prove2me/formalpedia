-- Prove2me | Theorems.hex_81.hex_55.Thm_HlawkaCodex84SOSPolynomial_polynomial_row2
-- name    : HlawkaCodex84SOSPolynomial.polynomial_row2
-- status  : Proved
-- author  : @moona3k
-- created : 2026-10-06T07:42:58.033795+00:00
-- url     : https://prove2.me/theorems/81551b51-5eb3-4100-b6de-33cbfbddf390
-- title:
--   Exact polynomial reconstruction of Hlawka cutoff-84 SOS matrix, row 2
-- statement:
--   Let $e\in\mathbb{R}^9$ be an arbitrary perturbation, and let C(e) be the quadratic sum-of-squares matrix and B(e) the radial comparison matrix specified by the exact rational cutoff-84 certificate. For every column $j\in\{0,1,2\}$, row 2 agrees exactly:
--
--   $$C(e)_{2j}=B(e)_{2j}.$$
--
--   This identity holds for all real perturbations, without a box restriction. Together the three row identities identify the stored sum-of-squares expression with the original radial comparison matrix.
-- source:
--   https://prove2.me/campaigns/sharp-diagonal-hlawka-constant; Codex cutoff84 continuation, Hlawka84_QuadraticSOSBridge.certificateMatrix_eq_comparison, split into three exact rows.

import Definitions.hex_89.hex_68.Def_HlawkaCodex84_SOSPolynomialData
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 1000000

namespace HlawkaCodex84SOSPolynomial
theorem polynomial_row2 : ∀ (e : Fin 9 → ℝ) (j : Fin 3), HlawkaCodex84SOSPolynomialData.certificateMatrix e 2 j = HlawkaCodex84SOSPolynomialData.comparisonMatrix e 2 j := by sorry
end HlawkaCodex84SOSPolynomial
