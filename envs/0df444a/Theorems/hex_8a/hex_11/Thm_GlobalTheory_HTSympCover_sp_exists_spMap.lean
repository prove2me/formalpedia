-- Prove2me | Theorems.hex_8a.hex_11.Thm_GlobalTheory_HTSympCover_sp_exists_spMap
-- name    : GlobalTheory.HTSympCover.sp_exists_spMap
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T19:17:19.565989+00:00
-- url     : https://prove2.me/theorems/8a11b188-2b4d-505c-8b56-53bc2085ce89
-- title:
--   HTSymp Cover: sp exists sp Map
-- statement:
--   The HTSymp Cover construction uses the sp exists sp Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUniqueSimilitudeBetweenSymplecticLevels.lean#L27-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUniqueSimilitudeBetweenSymplecticLevels.lean#L27-L28

import Mathlib
import Definitions.hex_d1.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZetaAwayPowSelf
import Definitions.hex_3b.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelOnFibreUniqueTwist
import Definitions.hex_72.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCycAwayHomComplex
import Definitions.hex_b4.hex_32.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsUniqueWeilIs
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_9b.hex_e6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_AlphaPair
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_0a.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueSimilitudeBetweenSymplecticLevels
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.SiegelTor GlobalTheory.HTSympCover
noncomputable section
open GlobalTheory GlobalTheory.HTSympCover
open scoped TensorProduct

theorem GlobalTheory.HTSympCover.sp_exists_spMap {A B : Type} [CommRing A] [CommRing B] (g : Sp B ⟶ Sp A) : ∃ f : A →+* B, g = spMap f := by sorry
