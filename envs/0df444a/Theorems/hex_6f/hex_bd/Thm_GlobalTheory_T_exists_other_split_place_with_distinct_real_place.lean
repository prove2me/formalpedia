-- Prove2me | Theorems.hex_6f.hex_bd.Thm_GlobalTheory_T_exists_other_split_place_with_distinct_real_place
-- name    : GlobalTheory.T.exists_other_split_place_with_distinct_real_place
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:05:24.358631+00:00
-- url     : https://prove2.me/theorems/6fbd2cd2-94a3-506d-9888-3e6b71462fc2
-- title:
--   T: exists other split place with distinct real place
-- statement:
--   The T construction uses the exists other split place with distinct real place property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsOtherSplitPlaceWithDistinctRealPlaceStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsOtherSplitPlaceWithDistinctRealPlaceStatement.lean#L8-L9

import Mathlib
import Definitions.hex_d6.hex_14.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsOtherSplitPlaceWithDistinctRealPlace
import Definitions.hex_42.hex_60.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EqOneOfMemLev
import Definitions.hex_57.hex_db.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsOtherSplitPlaceWithDistinctRealPlaceStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host
open GlobalTheory.HeckeUnrExt
open GlobalTheory.IndefiniteRowSideFullHecke.UnitaryHeckeCharacterIdele (ideleMap ideleConj)
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_other_split_place_with_distinct_real_place : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (w₀ : HeightOneSpectrum (𝓞 E)), ∃ w₁ : HeightOneSpectrum (𝓞 E), GlobalTheory.UnitaryBC.IsSplitAt w₁ ∧ w₁.under (𝓞 (maximalRealSubfield E)) ≠ w₀.under (𝓞 (maximalRealSubfield E)) := by sorry
