-- Prove2me | Theorems.hex_c6.hex_67.Thm_Prove2MeUpperLowerLurothInterval_closure_lowerDigitSet_mem_or_prefix
-- name    : Prove2MeUpperLowerLurothInterval.closure_lowerDigitSet_mem_or_prefix
-- status  : Proved
-- author  : @もち
-- created : 2026-12-09T10:56:14.330675+00:00
-- url     : https://prove2.me/theorems/c667a6ba-b3ce-5ed9-b7bb-33284b5b9316
-- title:
--   Elements of closure (lowerDigitSet k) are in B or finite-prefix endpoints
-- statement:
--   For $k \ge 3$, every point of $\overline{\mathrm{lowerDigitSet}(k)}$ either lies in $\mathrm{lowerDigitSet}(k)$ or equals $f_w(0)$ for a finite word $w$ of digits $\ge k$.
-- source:
--   Gravgaard–Lee, Conjecture 2.6 (Section 2, eq. 2)

import Definitions.hex_38.hex_21.Def_Prove2MeUpperLowerLurothInterval
import Definitions.hex_c3.hex_43.Def_Prove2MeUpperLowerLurothInterval_Prefix
open Prove2MeUpperLowerLurothInterval

theorem Prove2MeUpperLowerLurothInterval.closure_lowerDigitSet_mem_or_prefix (k : ℕ) (hk : 3 ≤ k) : ∀ y ∈ closure (lowerDigitSet k), y ∈ lowerDigitSet k ∨ ∃ w : List ℕ, (∀ d ∈ w, k ≤ d) ∧ y = lurothWord w 0 := by sorry
