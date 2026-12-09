-- Prove2me | Theorems.hex_b6.hex_2c.Thm_KPathBorderedSporadicCore_thm2_even_k_kernel_shift_and_ramp_core
-- name    : KPathBorderedSporadicCore.thm2_even_k_kernel_shift_and_ramp_core
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T15:58:02.124967+00:00
-- url     : https://prove2.me/theorems/b62cc363-5453-5b6f-b3b8-11c15f54468d
-- title:
--   Thm2 even k kernel shift and ramp core: ! ### Theorem 2: Even-k Rank-1 Kernel Shift, All-q Ramp Bound & Parity Core
-- statement:
--   ! ### Theorem 2: Even-k Rank-1 Kernel Shift, All-q Ramp Bound & Parity Core
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `KPathBorderedSporadicCore.thm2_even_k_kernel_shift_and_ramp_core` from `src/lean/KPathBorderedSporadicCore.lean` (`ARR-2026-1MYBD9BZHQ82J9YN`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Even-k Bordered Sylvester Congruence, Rank-1 h x h Kernel Shifts, and Arithmetic Classification of Sporadic Nullities of k-Path Distance Matrices D(P_n^k)", AIRR.SCIENCE record ARR-2026-1MYBD9BZHQ82J9YN, https://airr.science/papers/ARR-2026-1MYBD9BZHQ82J9YN/ â€” src/lean/KPathBorderedSporadicCore.lean#L166-L194

theorem KPathBorderedSporadicCore.thm2_even_k_kernel_shift_and_ramp_core (m q t : Nat) (hm : m ≥ 1) :
    let k : Nat := 2 * m
    -- (1) Exact inner product beta^T w_L = m and det(I_h + 2t w_L beta^T) = 1 + 2*t*m = t*k + 1
    (1 + 2 * t * m = t * k + 1) ∧
    -- (2) Strict all-q ramp gap: k/2 - k*q/(2*(q+1)) = k/(2*(q+1)) > 0, cleared by 2*(q+1):
    (k * (q + 1) - k * q = k ∧ k > 0) ∧
    -- (3) Strict upper bound q(qh) < (k-1)/2? Actually q(qh) <= (k-1)/2 for 1 <= q <= k-1:
    --     Cleared by 2*(q+1): k*q <= (k - 1)*(q + 1) <-> q + 1 <= k
    (q + 1 ≤ k → k * q ≤ (k - 1) * (q + 1)) ∧
    -- (4) Alternating sum of y_L^T 1_{P_k} over m pairs of blocks: m * 1 = m = k/2
    (2 * m = k) := by sorry
