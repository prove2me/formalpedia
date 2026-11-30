-- Prove2me | Theorems.hex_57.hex_77.Thm_PermanentRollout_rootOfUnity_node_product_source_algebra
-- name    : PermanentRollout.rootOfUnity_node_product_source_algebra
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:56:38.420988+00:00
-- url     : https://prove2.me/theorems/5777c8ca-ba73-40ae-a501-08c2b0caca7b
-- title:
--   PermanentRollout.rootOfUnity_node_product_source_algebra
-- source:
--   https://github.com/openai/ten-proofs/tree/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6 | Permanent | external Lean 4.33.1 validation; bundle SHA256 8a836240c656ca1eb46e7ecec147014a94283bee53230c4428d90fa24026d93c

import Mathlib
import Definitions.hex_2b.hex_cd.Def_Permanent
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 100000
open PermanentRollout
open scoped BigOperators

theorem PermanentRollout.rootOfUnity_node_product_source_algebra
    {R : Type*} [CommRing R] [Algebra ℂ R]
    {d : ℕ} (hd : 0 < d) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ d) (x y : R) :
    (∏ j ∈ Finset.range d,
      (x + algebraMap ℂ R (2 * ζ ^ j) * y)) =
      x ^ d +
        algebraMap ℂ R (((-1 : ℂ) ^ (d + 1)) * (2 : ℂ) ^ d) * y ^ d := by sorry
