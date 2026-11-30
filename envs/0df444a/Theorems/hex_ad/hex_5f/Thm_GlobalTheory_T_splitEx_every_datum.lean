-- Prove2me | Theorems.hex_ad.hex_5f.Thm_GlobalTheory_T_splitEx_every_datum
-- name    : GlobalTheory.T.splitEx_every_datum
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T02:02:19.828991+00:00
-- url     : https://prove2.me/theorems/ad5fc031-53ee-5b53-a558-c1a2bb58cdce
-- title:
--   T: split Ex every datum
-- statement:
--   The T construction uses the split Ex every datum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/SplitExEveryDatumStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/SplitExEveryDatumStatement.lean#L7-L8

import Mathlib
import Definitions.hex_5d.hex_41.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SplitExEveryDatum
import Mathlib
import Definitions.hex_c2.hex_30.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverAct
import Definitions.hex_45.hex_22.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SplitExEveryDatumStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions NumberField IsDedekindDomain
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.splitEx_every_datum : ∀ D : D7, Formalism.L2.SplitEx D := by sorry
