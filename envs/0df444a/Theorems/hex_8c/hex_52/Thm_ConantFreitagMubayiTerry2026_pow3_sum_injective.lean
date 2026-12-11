-- Prove2me | Theorems.hex_8c.hex_52.Thm_ConantFreitagMubayiTerry2026_pow3_sum_injective
-- name    : ConantFreitagMubayiTerry2026.pow3_sum_injective
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-10T02:33:19.390217+00:00
-- url     : https://prove2.me/theorems/8c522d03-7ecf-5291-b58d-aa1d25441fff
-- title:
--   The Sidon property of powers of 3
-- statement:
--   If a <= b, a' <= b' and 3^a + 3^b = 3^a' + 3^b', then a = a' and b = b'.
-- source:
--   G. Conant, J. Freitag, D. Mubayi and C. Terry, A solution to the Erdős-Evans-Welsh problem, arXiv:2612.09330v1 (2026), Section 3, proof of Theorem thm:main2 (the Sidon set {1, 3, ..., 3^(n-1)})

import Definitions.hex_30.hex_5e.Def_ConantFreitagMubayiTerry2026_Defs
import Mathlib

namespace ConantFreitagMubayiTerry2026

open scoped BigOperators

theorem pow3_sum_injective {a b a' b' : ℕ} (hab : a ≤ b) (hab' : a' ≤ b')
    (h : 3 ^ a + 3 ^ b = 3 ^ a' + 3 ^ b') : a = a' ∧ b = b' := by sorry

end ConantFreitagMubayiTerry2026
