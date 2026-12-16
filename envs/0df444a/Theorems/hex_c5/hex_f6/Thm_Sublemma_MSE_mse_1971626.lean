-- Prove2me | Theorems.hex_c5.hex_f6.Thm_Sublemma_MSE_mse_1971626
-- name    : Sublemma.MSE.mse_1971626
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-16T20:18:43.825671+00:00
-- url     : https://prove2.me/theorems/c5f6888f-6c4f-50cb-8d94-2e954def2f42
-- title:
--   A necessary condition for a unique totient preimage
-- statement:
--   Suppose $n>0$ and every natural number $m$ satisfying $\varphi(m)=\varphi(n)$ equals $n$. Prove $4\mid n$.
-- source:
--   https://math.stackexchange.com/questions/1971626

import Mathlib.Data.Nat.Totient

set_option autoImplicit false

namespace Sublemma.MSE
theorem mse_1971626 : ∀ (n : ℕ), 0 < n →
    (∀ m : ℕ, m.totient = n.totient → m=n) → 4 ∣ n := by sorry
end Sublemma.MSE
