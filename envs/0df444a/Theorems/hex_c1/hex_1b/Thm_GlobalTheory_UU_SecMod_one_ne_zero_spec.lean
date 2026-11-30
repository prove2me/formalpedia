-- Prove2me | Theorems.hex_c1.hex_1b.Thm_GlobalTheory_UU_SecMod_one_ne_zero_spec
-- name    : GlobalTheory.UU.SecMod.one_ne_zero_spec
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-25T12:42:22.186327+00:00
-- url     : https://prove2.me/theorems/c11bd7fe-a209-539d-88b6-562993f36883
-- title:
--   Sec Mod: one ne zero spec
-- statement:
--   The Sec Mod construction uses the one ne zero spec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Uniformization/FinrankComplexReal.lean#L100-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Uniformization/FinrankComplexReal.lean#L100-L106

import Mathlib
import Definitions.hex_99.hex_09.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_SmulOneSecEqZeroIff
import Definitions.hex_9d.hex_0d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_LinCombTrivG
import Definitions.hex_14.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_FinrankComplexReal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
noncomputable section
open GlobalTheory GlobalTheory.UU
open GlobalTheory.UU.SecMod
variable {F : Type} [CommRing F] {Y : Scheme.{0}} {p : Y ⟶ Spec (CommRingCat.of F)} {N : LB Y}

theorem GlobalTheory.UU.SecMod.one_ne_zero_spec [Nontrivial F] :
    ofFun (𝟙 (Spec (CommRingCat.of F))) 1 ≠ 0 := by sorry
