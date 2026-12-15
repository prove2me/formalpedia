-- Prove2me | Theorems.hex_86.hex_f4.Thm_OpenAddr_yao_false
-- name    : OpenAddr.yao_false
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-11T23:26:00.677455+00:00
-- url     : https://prove2.me/theorems/86f4eb71-fdf5-57ff-ad57-d415374446b0
-- title:
--   Yao's conjecture is false
-- statement:
--   **Yao's conjecture is false** (FKK §1, consequence of Theorem 2). Yao (1985) conjectured that every greedy open-addressing scheme at load factor `1 - δ` has worst-case expected probe complexity at least `(1 - o(1)) δ⁻¹`. For `δ = 2⁻⁶⁴` and every `n ≥ 2^4160` there is a greedy scheme whose every insertion has expected probe complexity at most `δ⁻¹ / 2^40`.
-- source:
--   Farach-Colton–Krapivin–Kuszmaul, FOCS 2024, https://arxiv.org/abs/2501.02305

import Mathlib
import Definitions.hex_a1.hex_cb.Def_OpenAddr

namespace OpenAddr

/-- **Yao's conjecture is false** (FKK §1, consequence of Theorem 2). Yao (1985) conjectured
that every greedy open-addressing scheme at load factor `1 - δ` has worst-case expected
probe complexity at least `(1 - o(1)) δ⁻¹`. For `δ = 2⁻⁶⁴` and every `n ≥ 2^4160` there is a
greedy scheme whose every insertion has expected probe complexity at most `δ⁻¹ / 2^40`. -/
theorem yao_false (n : ℕ) (hn : 2 ^ 4160 ≤ n) :
    ∃ (H : ℕ) (S : Scheme n H), S.Valid (numIns n 64) ∧ S.Greedy ∧
      ∀ t < numIns n 64, S.expY t ≤ 2 ^ 64 / 2 ^ 40 := by
  sorry

end OpenAddr
