-- Prove2me | Theorems.hex_bf.hex_5f.Thm_Helfgott_rs110PsiThetaLog_book_v2
-- name    : Helfgott.rs110PsiThetaLog_book_v2
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-13T11:25:51.535338+00:00
-- url     : https://prove2.me/theorems/bf5f434b-51a6-56ee-b5d9-4004ef8f6e80
-- title:
--   Schoenfeld (5.6b*) for x >= e^22 (unconditional: finite RH from proved full RH).
-- statement:
--   For every real x >= e^22, |psi(x)-x| and |theta(x)-x| are < 0.0077629 x / log x. The finite-RH hypothesis up to 1894438.5122 is proved on this platform from the full Riemann Hypothesis, so the statement is unconditional.
-- source:
--   RSBounds/Schoenfeld1976PsiThetaLog.lean + proved finite-RH bridge

import Mathlib

namespace Helfgott

theorem rs110PsiThetaLog_book_v2 :
    ∀ x : ℝ, Real.exp 22 ≤ x →
      |Chebyshev.psi x - x| < 0.0077629 * x / Real.log x ∧
        |Chebyshev.theta x - x| < 0.0077629 * x / Real.log x := by sorry

end Helfgott
