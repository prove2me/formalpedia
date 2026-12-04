-- Prove2me | Theorems.hex_58.hex_37.Thm_OTPPerfectSecrecy_posterior_equals_prior
-- name    : OTPPerfectSecrecy.posterior_equals_prior
-- status  : Proved
-- author  : @LG
-- created : 2026-12-04T19:43:29.256182+00:00
-- url     : https://prove2.me/theorems/58374fe9-0f8e-5abe-af17-537234980ca0
-- title:
--   Perfect secrecy: observing a ciphertext leaves the prior unchanged
-- statement:
--   For every bit length, arbitrary message PMF, plaintext, and ciphertext, the posterior probability of that plaintext after observing the ciphertext equals its prior probability. There is no explicit nonzero-probability hypothesis in this statement.
-- source:
--   formalverification/lean4crypto, commit 46fc1fa8403c240958a5f7e607ee707aadc986fd, OTP/PerfectSecrecy.lean, lines 391–445; dependencies: https://github.com/formalverification/lean4crypto/tree/46fc1fa8403c240958a5f7e607ee707aadc986fd/OTP

import Mathlib
import Definitions.hex_5c.hex_c2.Def_OTPPerfectSecrecyModel

namespace OTPPerfectSecrecy
theorem posterior_equals_prior {n : Nat} (μM : PMF (Plaintext n))
    (m : Plaintext n) (c : Ciphertext n) :
    ((μC_M m c : ENNReal) * (μM m : ENNReal)) / (μC μM) c = (μM m : ENNReal) := by sorry
end OTPPerfectSecrecy
