-- Prove2me | Theorems.hex_80.hex_9a.Thm_GlobalTheory_FlagMod_mem_initSpan
-- name    : GlobalTheory.FlagMod.mem_initSpan
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T16:34:41.823135+00:00
-- url     : https://prove2.me/theorems/809a3bf2-c9e8-5623-ae30-4576d4229a8e
-- title:
--   Flag Mod: mem init Span
-- statement:
--   The Flag Mod construction uses the mem init Span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsUniqueSubMemInitSpan.lean#L32-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsUniqueSubMemInitSpan.lean#L32-L54

import Mathlib
import Definitions.hex_40.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsChartOfIsLocalRing
import Definitions.hex_8c.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsUniqueSubMemInitSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FlagMod
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Reg
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv mkT tanM_ext tv_mem actR)
attribute [local instance] Over.cartesianMonoidalCategory
variable {R : Type} [CommRing R] {m : ℕ}
variable {N : Type} [AddCommGroup N] [Module R N]

theorem GlobalTheory.FlagMod.mem_initSpan {v : Fin m → N} {i : ℕ} {w : N} :
    w ∈ initSpan R v i ↔ ∃ a : Fin m → R, (∀ j : Fin m, i ≤ j → a j = 0) ∧ ∑ j, a j • v j = w := by sorry
