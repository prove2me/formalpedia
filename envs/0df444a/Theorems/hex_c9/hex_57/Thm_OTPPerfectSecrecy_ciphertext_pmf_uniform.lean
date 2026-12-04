-- Prove2me | Theorems.hex_c9.hex_57.Thm_OTPPerfectSecrecy_ciphertext_pmf_uniform
-- name    : OTPPerfectSecrecy.ciphertext_pmf_uniform
-- status  : Proved
-- author  : @LG
-- created : 2026-12-04T19:42:38.962784+00:00
-- url     : https://prove2.me/theorems/c9572ee3-3097-5a8d-b35f-fd4ea9edc25e
-- title:
--   The marginal ciphertext PMF is uniform
-- statement:
--   For every bit length and message PMF, the full marginal PMF of the ciphertext equals the uniform PMF on the ciphertext type.
-- source:
--   formalverification/lean4crypto, commit 46fc1fa8403c240958a5f7e607ee707aadc986fd, OTP/PerfectSecrecy.lean, lines 328–338; dependencies: https://github.com/formalverification/lean4crypto/tree/46fc1fa8403c240958a5f7e607ee707aadc986fd/OTP

import Mathlib
import Definitions.hex_5c.hex_c2.Def_OTPPerfectSecrecyModel

namespace OTPPerfectSecrecy
theorem ciphertext_pmf_uniform {n : Nat} (μM : PMF (Plaintext n)) :
    μC μM = PMF.uniformOfFintype (Ciphertext n) := by sorry
end OTPPerfectSecrecy
