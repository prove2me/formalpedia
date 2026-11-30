-- Prove2me | Theorems.hex_7d.hex_54.Thm_P2M_FubiniStudyChowHeightFormula__Adr_isNilpotent_of_isNilDP_ce112894196f
-- name    : P2M_FubiniStudyChowHeightFormula__Adr_isNilpotent_of_isNilDP_ce112894196f
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:07:04.3393+00:00
-- url     : https://prove2.me/theorems/7d54f464-1c56-5ce6-97c5-14e30b21f7ff
-- title:
--   P2 M Fubini Study Chow Height Formula  Adr is Nilpotent of is Nil DP ce112894196f: P2 M Fubini Study Chow Height Formula  Adr is Nilpotent of is Nil DP ce112894196f
-- statement:
--   The P2 M Fubini Study Chow Height Formula  Adr is Nilpotent of is Nil DP ce112894196f construction uses the P2 M Fubini Study Chow Height Formula  Adr is Nilpotent of is Nil DP ce112894196f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/DividedPowerAlgebras/IsNilpotentOfIsNilDP.lean#L50-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/DividedPowerAlgebras/IsNilpotentOfIsNilDP.lean#L50-L129

import Mathlib
import Definitions.hex_5f.hex_0e.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_ExistsAdj
import Definitions.hex_8e.hex_f0.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_IsNilpotentOfIsNilDP
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry DividedPowers
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.PDA
open FubiniStudyChowHeightFormula₂ FubiniStudyChowHeightFormula₂.Adr
variable {P A B C : Type} [CommRing P] [CommRing A] [CommRing B] [CommRing C]

theorem P2M_FubiniStudyChowHeightFormula__Adr_isNilpotent_of_isNilDP_ce112894196f {J : Ideal B} {δ : DividedPowers J} (h : IsNilDP δ) : IsNilpotent J := by sorry

alias «FubiniStudyChowHeightFormula₂».«Adr».«isNilpotent_of_isNilDP» := P2M_FubiniStudyChowHeightFormula__Adr_isNilpotent_of_isNilDP_ce112894196f
