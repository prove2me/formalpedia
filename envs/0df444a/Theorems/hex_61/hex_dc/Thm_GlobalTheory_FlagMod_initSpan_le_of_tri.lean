-- Prove2me | Theorems.hex_61.hex_dc.Thm_GlobalTheory_FlagMod_initSpan_le_of_tri
-- name    : GlobalTheory.FlagMod.initSpan_le_of_tri
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T16:34:45.147228+00:00
-- url     : https://prove2.me/theorems/61dcc136-550d-52b5-9a40-2d41af6f9678
-- title:
--   Flag Mod: init Span le of tri
-- statement:
--   The Flag Mod construction uses the init Span le of tri property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsUniqueSubMemInitSpan.lean#L59-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsUniqueSubMemInitSpan.lean#L59-L63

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

theorem GlobalTheory.FlagMod.initSpan_le_of_tri {v v' : Fin m → N} {B : Matrix (Fin m) (Fin m) R} (hB : B.BlockTriangular id)
    (h : ∀ i, v' i = ∑ j, B j i • v j) (i : ℕ) : initSpan R v' i ≤ initSpan R v i := by sorry
