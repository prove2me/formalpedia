-- Prove2me | Theorems.hex_95.hex_67.Thm_Helfgott_LSQ41_psi_large_book
-- name    : Helfgott.LSQ41_psi_large_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-12T04:32:32.160091+00:00
-- url     : https://prove2.me/theorems/9567e0ab-e008-5e34-9b59-20b70227741f
-- title:
--   LSQ41 psi two-sided bound, range 10^6 <= n <= 10^17
-- statement:
--   For $10^6\le n\le 10^{17}$, $|\psi(n)-n|\le c_W(8)\,\sqrt n$, where $c_W(8)$ is the explicit piecewise-rational coefficient from the Weil-window major-arc estimate under Platt\'s GRH verification up to $10^8$. The coefficient is inlined as its rational case table.
-- source:
--   Helfgott arXiv:1501.05438; calr3 Explicit/PsiRanges1e8 psi_mid8.

import Mathlib
set_option maxHeartbeats 0
open Finset
open scoped BigOperators Classical ArithmeticFunction.vonMangoldt

namespace Helfgott

theorem LSQ41_psi_large_book {n : ℕ} (h1 : 1000000 ≤ n) (h2 : n ≤ 10 ^ 17) :
    |∑ m ∈ Icc 1 n, (Λ m : ℝ) - n| ≤ (if (n : ℝ) ≤ (3200000 : ℝ) then (821/25 : ℝ) else (if (n : ℝ) ≤ (10000000 : ℝ) then (797/25 : ℝ) else (if (n : ℝ) ≤ (32000000 : ℝ) then (787/25 : ℝ) else (if (n : ℝ) ≤ (100000000 : ℝ) then (627/20 : ℝ) else (if (n : ℝ) ≤ (320000000 : ℝ) then (1583/50 : ℝ) else (if (n : ℝ) ≤ (1000000000 : ℝ) then (804/25 : ℝ) else (if (n : ℝ) ≤ (3200000000 : ℝ) then (1653/50 : ℝ) else (if (n : ℝ) ≤ (10000000000 : ℝ) then (341/10 : ℝ) else (if (n : ℝ) ≤ (32000000000 : ℝ) then (886/25 : ℝ) else (if (n : ℝ) ≤ (100000000000 : ℝ) then (1847/50 : ℝ) else (if (n : ℝ) ≤ (320000000000 : ℝ) then (968/25 : ℝ) else (if (n : ℝ) ≤ (1000000000000 : ℝ) then (4061/100 : ℝ) else (if (n : ℝ) ≤ (3200000000000 : ℝ) then (2141/50 : ℝ) else (if (n : ℝ) ≤ (10000000000000 : ℝ) then (1127/25 : ℝ) else (if (n : ℝ) ≤ (32000000000000 : ℝ) then (2379/50 : ℝ) else (if (n : ℝ) ≤ (100000000000000 : ℝ) then (5027/100 : ℝ) else (if (n : ℝ) ≤ (320000000000000 : ℝ) then (5489/100 : ℝ) else (if (n : ℝ) ≤ (1000000000000000 : ℝ) then (3069/50 : ℝ) else (if (n : ℝ) ≤ (3200000000000000 : ℝ) then (733/10 : ℝ) else (if (n : ℝ) ≤ (10000000000000000 : ℝ) then (377/4 : ℝ) else (if (n : ℝ) ≤ (32000000000000000 : ℝ) then (265/2 : ℝ) else (199 : ℝ)))))))))))))))))))))) * √(n : ℝ) := by sorry

end Helfgott
