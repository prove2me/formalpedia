-- Prove2me | Theorems.hex_ab.hex_e8.Thm_KPathBorderedSporadicCore_thm1_even_k_bordered_schur_and_rank2_core
-- name    : KPathBorderedSporadicCore.thm1_even_k_bordered_schur_and_rank2_core
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T15:57:56.277319+00:00
-- url     : https://prove2.me/theorems/abe83a03-cd03-53f1-bb5c-bdbd4ab5dd12
-- title:
--   Thm1 even k bordered schur and rank2 core: ! ### Theorem 1: Even-k Bordered Sylvester Congruence & Sherman-Morrison Induction Core
-- statement:
--   ! ### Theorem 1: Even-k Bordered Sylvester Congruence & Sherman-Morrison Induction Core
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `KPathBorderedSporadicCore.thm1_even_k_bordered_schur_and_rank2_core` from `src/lean/KPathBorderedSporadicCore.lean` (`ARR-2026-1MYBD9BZHQ82J9YN`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Even-k Bordered Sylvester Congruence, Rank-1 h x h Kernel Shifts, and Arithmetic Classification of Sporadic Nullities of k-Path Distance Matrices D(P_n^k)", AIRR.SCIENCE record ARR-2026-1MYBD9BZHQ82J9YN, https://airr.science/papers/ARR-2026-1MYBD9BZHQ82J9YN/ â€” src/lean/KPathBorderedSporadicCore.lean#L29-L162

theorem KPathBorderedSporadicCore.thm1_even_k_bordered_schur_and_rank2_core (m t : Int) :
    let k : Int := 2 * m
    let h : Int := k - 1
    -- (1) Exact rank-1 + linear border-shift factorization: k*t*(h*t + 1) - t = h*t*(k*t + 1)
    (k * t * (h * t + 1) - t = h * t * (k * t + 1)) ∧
    -- (2) Sherman-Morrison induction numerator for E_R^T T_{(t+1)P_k}^{-1} 1:
    --     -t*((t+1)*k + 1) + t*k = -t*(t*k + 1)
    ((-t) * ((t + 1) * k + 1) + t * k = (-t) * (t * k + 1)) ∧
    -- (3) Final update numerator: ((t+1)*k + 1) + t = (t + 1)*(k + 1)
    (((t + 1) * k + 1) + t = (t + 1) * (k + 1)) ∧
    -- (4) Rank-2 full k x k kernel determinant at r = 0:
    --     (t*k + 1)*(-m*t) + t^2 * m = -m*t*(h*t + 1)
    ((t * k + 1) * (-(m * t)) + t * t * m = -(m * t * (h * t + 1))) ∧
    -- (5) Base-case t = 1 specialization: m*1*(h*1 + 1) = m*k = k^2 / 2
    (m * 1 * (h * 1 + 1) = m * k) ∧
    -- (6) Cancellation of quadratic lambda^2 term in even-k bordered Schur determinant:
    --     For any scalars (g, a, q, lam):
    --     (g - lam*a + lam*lam*q/4)*(1 - lam*q) + lam*(a - lam*q/2)^2
    --     Cleared by 4:
    (∀ g a q lam : Int,
      (4 * g - 4 * lam * a + lam * lam * q) * (1 - lam * q)
        + lam * (2 * a - lam * q) * (2 * a - lam * q)
      = 4 * g - 4 * lam * (g * q + a - a * a) + lam * lam * q) := by sorry
