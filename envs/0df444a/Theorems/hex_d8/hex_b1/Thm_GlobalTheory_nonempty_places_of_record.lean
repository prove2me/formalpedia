-- Prove2me | Theorems.hex_d8.hex_b1.Thm_GlobalTheory_nonempty_places_of_record
-- name    : GlobalTheory.nonempty_places_of_record
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T14:49:17.610398+00:00
-- url     : https://prove2.me/theorems/d8b1d8b1-b9ad-571e-8dfb-b8227bb62634
-- title:
--   Global Theory: nonempty places of record
-- statement:
--   The Global Theory construction uses the nonempty places of record property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/NonemptyPlacesOfRecord.lean#L9-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/NonemptyPlacesOfRecord.lean#L9-L14

import Mathlib
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_b1.hex_d7.Def_Formalism_LocalRingCardinality_DataKerI
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_5e.hex_74.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NonemptyPlacesOfRecord
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions Formalism.BasicNotions Formalism.MainNotions.G Classical
open GlobalTheory

theorem GlobalTheory.nonempty_places_of_record (D : D7) : Nonempty D.what₂.places.Pl := by sorry
