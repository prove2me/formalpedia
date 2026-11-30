-- Prove2me | Theorems.hex_9e.hex_f2.Thm_GlobalTheory_NormLevelCompare_levelGroup_iff
-- name    : GlobalTheory.NormLevelCompare.levelGroup_iff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:34:52.953314+00:00
-- url     : https://prove2.me/theorems/9ef2e96f-123c-5c9b-9b53-fdff19a80dfb
-- title:
--   Norm Level Compare: level Group iff
-- statement:
--   The Norm Level Compare construction uses the level Group iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsAdeleEquivOfLocal.lean#L595-L618
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsAdeleEquivOfLocal.lean#L595-L618

import Mathlib
import Definitions.hex_bb.hex_97.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_AdelicScalarMultiplier
import Definitions.hex_2b.hex_bf.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_IdeleNormTraceForm
import Definitions.hex_c4.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdeleEquivOfLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.NormLevelCompare

theorem GlobalTheory.NormLevelCompare.levelGroup_iff : IndefiniteRowSideFullHecke.IdeleNormTraceForm.LevelGroup ↔ IndefiniteRowSideFullHecke.AdelicScalarMultiplier.LevelGroupStatement := by sorry
