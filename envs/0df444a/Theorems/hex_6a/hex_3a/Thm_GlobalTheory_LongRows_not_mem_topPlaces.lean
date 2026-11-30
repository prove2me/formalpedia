-- Prove2me | Theorems.hex_6a.hex_3a.Thm_GlobalTheory_LongRows_not_mem_topPlaces
-- name    : GlobalTheory.LongRows.not_mem_topPlaces
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T07:19:06.628036+00:00
-- url     : https://prove2.me/theorems/6a3abe00-3eba-4e17-8e27-7b313f8447b7
-- title:
--   Long Rows: not mem top Places
-- statement:
--   The Long Rows construction uses the not mem top Places property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/NotMemTopPlaces.lean#L9-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/NotMemTopPlaces.lean#L9-L26

import Mathlib
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_b1.hex_d7.Def_Formalism_LocalRingCardinality_DataKerI
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_d4.hex_be.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NotMemTopPlaces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions Formalism.BasicNotions Formalism.MainNotions.G Classical
open GlobalTheory GlobalTheory.LongRows

theorem GlobalTheory.LongRows.not_mem_topPlaces (D : D7) (z : Bool × HH D) (h : ¬ IsTopPl D z) :
    (D.eTau (tauPl D z) : D.R.GG) ∉ D.host.topPlaces := by sorry
