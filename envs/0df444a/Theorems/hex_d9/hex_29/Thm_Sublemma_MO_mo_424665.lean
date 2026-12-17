-- Prove2me | Theorems.hex_d9.hex_29.Thm_Sublemma_MO_mo_424665
-- name    : Sublemma.MO.mo_424665
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-17T01:23:41.158616+00:00
-- url     : https://prove2.me/theorems/d92917f0-c2cc-5795-a44b-ea18dabb2c50
-- title:
--   A harmonic function on a three-cycle
-- statement:
--   # A harmonic function on a three-cycle
--
--   This verifies a concrete case of the cycle-graph example in the question: on
--   C₃, there is a Z/3Z-harmonic function distinguishing vertices 0 and 1.
--   The two neighbours of x are x+1 and x-1 modulo 3.
--
--   Source: https://mathoverflow.net/questions/424665
--   Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-- source:
--   https://mathoverflow.net/questions/424665

import Mathlib

set_option autoImplicit false

namespace Sublemma.MO
theorem mo_424665 : ∃ f : ZMod 3 → ZMod 3,
    (∀ x, 2 * f x = f (x+1) + f (x-1)) ∧ f 0 ≠ f 1 := by sorry
end Sublemma.MO
