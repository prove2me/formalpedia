-- Prove2me | Theorems.hex_49.hex_05.Thm_GlobalTheory_IndefiniteRowSideFullHecke_GoodPairSystems_TwistedPlaceSettings_inW1
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.GoodPairSystems.TwistedPlaceSettings.inW1
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T13:45:34.082343+00:00
-- url     : https://prove2.me/theorems/490526e5-ec3a-5731-8f36-9009fa1e89e8
-- title:
--   Twisted Place Settings: in W1
-- statement:
--   The Twisted Place Settings construction uses the in W1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/NonGaloisCusps/GoodPairSystems.lean#L108-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/NonGaloisCusps/GoodPairSystems.lean#L108-L112

import Mathlib
import Definitions.hex_6c.hex_68.Def_Formalism_SharpRestriction_LevelLetterCocycles_IntegralHeckeForms
import Definitions.hex_31.hex_f0.Def_Formalism_SharpRestriction_LevelLetterCocycles_BlochKatoPhases
import Definitions.hex_19.hex_51.Def_Formalism_LocalRingCardinality_DataNChoice
import Definitions.hex_21.hex_f1.Def_Formalism_LocalRingCardinality_DataNChTie
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_fb.hex_a8.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_GoodPairSystems
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.GoodPairSystems
variable (D : D7)
variable {D}

theorem GlobalTheory.IndefiniteRowSideFullHecke.GoodPairSystems.TwistedPlaceSettings.inW1 {twI : D.what₂.places.Pl → D.ntw.Tw} (h : TwistedPlaceSettings D twI) {w : D.what₂.places.Pl}
    (hw : Twisted D w) : D.ntw.NonzeroIndexPlace (twI w) := by sorry
