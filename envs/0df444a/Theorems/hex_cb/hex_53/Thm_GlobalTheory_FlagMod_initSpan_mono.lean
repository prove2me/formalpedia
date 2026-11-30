-- Prove2me | Theorems.hex_cb.hex_53.Thm_GlobalTheory_FlagMod_initSpan_mono
-- name    : GlobalTheory.FlagMod.initSpan_mono
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T16:34:23.155445+00:00
-- url     : https://prove2.me/theorems/cb532b48-f551-5b88-a004-7f0f611edd90
-- title:
--   Flag Mod: init Span mono
-- statement:
--   The Flag Mod construction uses the init Span mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsUniqueSubMemInitSpan.lean#L56-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsUniqueSubMemInitSpan.lean#L56-L57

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

theorem GlobalTheory.FlagMod.initSpan_mono (v : Fin m → N) {i i' : ℕ} (h : i ≤ i') : initSpan R v i ≤ initSpan R v i' := by sorry
