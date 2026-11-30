-- Prove2me | Theorems.hex_a4.hex_a2.Thm_UpperTheory_Ram_Sector_eight_sq_le
-- name    : UpperTheory.Ram.Sector.eight_sq_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T02:25:34.307464+00:00
-- url     : https://prove2.me/theorems/a4a2fefd-4d80-4740-aac9-3d6adb089a72
-- title:
--   Sector: eight sq le
-- statement:
--   The Sector construction uses the eight sq le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/RamifiedDiscriminants/Sector.lean#L114-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/RamifiedDiscriminants/Sector.lean#L114-L121

import Mathlib
import Definitions.hex_30.hex_14.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RamifiedDiscriminants_Sector
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex
open UpperTheory UpperTheory.Ram UpperTheory.Ram.Sector

theorem UpperTheory.Ram.Sector.eight_sq_le {f r : ℕ} (hf : 1 ≤ f) (hr : 2 ≤ r) : 8 * f ^ 2 ≤ 2 ^ (f * r ^ 2) := by sorry
