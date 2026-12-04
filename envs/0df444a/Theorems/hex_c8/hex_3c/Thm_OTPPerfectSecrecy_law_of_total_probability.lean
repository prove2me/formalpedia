-- Prove2me | Theorems.hex_c8.hex_3c.Thm_OTPPerfectSecrecy_law_of_total_probability
-- name    : OTPPerfectSecrecy.law_of_total_probability
-- status  : Proved
-- author  : @LG
-- created : 2026-12-04T19:41:46.285706+00:00
-- url     : https://prove2.me/theorems/c83c0631-57c1-528c-9ac9-86a0c1fd5bb6
-- title:
--   Law of total probability for the ciphertext
-- statement:
--   For every bit length, arbitrary message PMF, and ciphertext, the marginal ciphertext probability is the sum over plaintexts of the message probability times the fixed-message ciphertext probability.
-- source:
--   formalverification/lean4crypto, commit 46fc1fa8403c240958a5f7e607ee707aadc986fd, OTP/PerfectSecrecy.lean, lines 296–302; dependencies: https://github.com/formalverification/lean4crypto/tree/46fc1fa8403c240958a5f7e607ee707aadc986fd/OTP

import Mathlib
import Definitions.hex_5c.hex_c2.Def_OTPPerfectSecrecyModel

namespace OTPPerfectSecrecy
theorem law_of_total_probability {n : Nat} (μM : PMF (Plaintext n)) (c : Ciphertext n) :
    (μC μM) c = ∑' m, (μM m : ENNReal) * (μC_M m c : ENNReal) := by sorry
end OTPPerfectSecrecy
