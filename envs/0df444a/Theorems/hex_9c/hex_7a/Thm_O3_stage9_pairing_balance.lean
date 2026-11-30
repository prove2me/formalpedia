-- Prove2me | Theorems.hex_9c.hex_7a.Thm_O3_stage9_pairing_balance
-- name    : O3.stage9_pairing_balance
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:29:14.502452+00:00
-- url     : https://prove2.me/theorems/9c7abf3a-74ee-5712-885f-4b3070e9b65e
-- title:
--   O3: stage9 pairing balance
-- statement:
--   Native proof of the exact quadratic balance in the source certificate.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage9Pairing.lean#L82-L219
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage9Pairing.lean#L82-L219

import Definitions.hex_c9.hex_84.Def_O3_Stage9Theta
import Definitions.hex_0e.hex_94.Def_O3_Stage9Telescoping
import Definitions.hex_38.hex_aa.Def_O3_Stage9Certificate
import Definitions.hex_0e.hex_16.Def_O3_Stage9Pairing
set_option autoImplicit true
open scoped BigOperators
open O3

theorem O3.stage9_pairing_balance {d : ℕ}
    (n : ℕ) (hn : 1 ≤ n) (M : ℝ) (hM : M ≠ 0)
    (g v : ℕ → Vec d)
    (hvelocity : ∀ k, 1 ≤ k → k ≤ n →
      M • (v k - v (k - 1)) =
        (-stage9Theta n k) •
          (stage9P (stage9Theta n) g k + stage9P (stage9Theta n) g (k + 1))) :
    Stage9Certificate.ogmgPairingAggregate n (stage9Kappa n)
        (stage9PairTerm g v) =
      ((stage9Theta n 0) ^ 2 * (lpNorm 2 (g n)) ^ (2 : ℕ) -
          (lpNorm 2 (g 0)) ^ (2 : ℕ)) / (2 * M) := by sorry
