-- Prove2me | Theorems.hex_8a.hex_97.Thm_FullNonlocality_result_appF_qutrit
-- name    : FullNonlocality.result_appF_qutrit
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:44:45.003287+00:00
-- url     : https://prove2.me/theorems/8a974ccf-107a-559c-85d5-c7fdcfa817b9
-- title:
--   Result (Appendix F) — two-qutrit states with $\lambda_{\min}\ge(22-\sqrt{259})/18\approx0.328$ are fully nonlocal
-- statement:
--   Let $\lambda=(\lambda_0,\lambda_1,\lambda_2)$ be Schmidt coefficients. If $\frac{22-\sqrt{259}}{18}\le\lambda_{\min}$ $(\approx0.328)$, then the bipartite qutrit state $|\psi\rangle_{AB}=\sum_{i=0}^{2}\sqrt{\lambda_i}|ii\rangle$ is fully nonlocal. (The upper bound $\lambda_{\min}\le\frac13$ printed in (F6) holds for all Schmidt coefficients of a qutrit.)
--
--   Differences from the source:
--   - reading: "0.328 ≈ (22 − √259)/18 ≤ λ_min ≤ 1/3" (F6) → hypothesis (22 − √259)/18 ≤ λ_min only; reason: λ_min ≤ 1/3 holds for any three nonnegative coefficients summing to 1, and "0.328 ≈" is a numerical annotation; neither restricts the statement
-- source:
--   Renner, Lobo, Konderak, Augusiak, Acín, arXiv:2604.26605v1, Result (Appendix F), p. 14

import Mathlib
import Definitions.hex_81.hex_76.Def_FullNonlocality_QuantumBehaviour
import Definitions.hex_f6.hex_58.Def_FullNonlocality_Schmidt

set_option autoImplicit false

namespace FullNonlocality

/-- Result (Appendix F) (arXiv:2604.26605v1, Eq. (F6), p. 14): a two-qutrit state
`∑_{i=0}^{2} √λ_i |ii⟩` is fully nonlocal if `(22 − √259)/18 ≤ λ_min` (`≈ 0.328`; `λ_min ≤ 1/3`
holds automatically). -/
theorem result_appF_qutrit (lam : Fin 3 → ℝ) (hlam : IsSchmidtCoeffs lam)
    (hmin : (22 - Real.sqrt 259) / 18 ≤ lamMin lam) :
    IsFullyNonlocalState (pureState (schmidtVec lam)) := by sorry

end FullNonlocality
