-- Prove2me | Theorems.hex_b9.hex_d2.Thm_Sublemma_MO_mo_158836
-- name    : Sublemma.MO.mo_158836
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-16T23:22:21.04433+00:00
-- url     : https://prove2.me/theorems/b9d2a302-0621-59b4-aee8-a03ed59ad5c0
-- title:
--   The degree-one trace case
-- statement:
--   # The degree-one trace case
--
--   For the degree-one extension in the question, the trace is the identity.
--   Hence, for every positive exponent k, the elements with both trace(x)=0 and
--   trace(xᵏ)=0 are exactly {0}. We state this for the prime field ℤ/pℤ.
--
--   Source: https://mathoverflow.net/questions/158836
--   Formalization: AI-generated with Codex, submitted by @Genbox.
-- source:
--   https://mathoverflow.net/questions/158836

import Mathlib

set_option autoImplicit false

namespace Sublemma.MO
theorem mo_158836 : ∀ p k : ℕ, p.Prime → 0 < k → ∀ x : ZMod p,
    (Algebra.trace (ZMod p) (ZMod p) x = 0 ∧
      Algebra.trace (ZMod p) (ZMod p) (x ^ k) = 0) ↔ x = 0 := by sorry
end Sublemma.MO
