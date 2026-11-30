-- Prove2me | Theorems.hex_72.hex_6d.Thm_UpperTheory_Ram_Sector_le_of_mul_le
-- name    : UpperTheory.Ram.Sector.le_of_mul_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T02:25:41.289898+00:00
-- url     : https://prove2.me/theorems/726d3dc0-1d0b-465b-950e-845759ef9644
-- title:
--   Sector: le of mul le
-- statement:
--   The Sector construction uses the le of mul le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/RamifiedDiscriminants/Sector.lean#L123-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/RamifiedDiscriminants/Sector.lean#L123-L134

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

theorem UpperTheory.Ram.Sector.le_of_mul_le {w N : ℕ} (hw : w ≤ 2 ^ N) {a M : ENNReal}
    (h : ENNReal.ofReal ((1 / 16 : ℝ) ^ N) * a ≤ w * M) : ENNReal.ofReal ((1 / 32 : ℝ) ^ N) * a ≤ M := by sorry
