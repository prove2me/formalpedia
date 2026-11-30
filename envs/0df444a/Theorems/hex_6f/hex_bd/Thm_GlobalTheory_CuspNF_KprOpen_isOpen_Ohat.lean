-- Prove2me | Theorems.hex_6f.hex_bd.Thm_GlobalTheory_CuspNF_KprOpen_isOpen_Ohat
-- name    : GlobalTheory.CuspNF.KprOpen.isOpen_Ohat
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T22:38:10.651132+00:00
-- url     : https://prove2.me/theorems/6fbde548-e082-5923-ba37-bd3445254a0c
-- title:
--   Kpr Open: is Open Ohat
-- statement:
--   The Kpr Open construction uses the is Open Ohat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/IsOpenOhat.lean#L34-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/IsOpenOhat.lean#L34-L40

import Mathlib
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_DifferentiableAtChart
import Definitions.hex_9b.hex_68.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsOpenOhat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CuspNF Matrix Topology
open GlobalTheory GlobalTheory.CuspNF GlobalTheory.CuspNF.KprOpen

theorem GlobalTheory.CuspNF.KprOpen.isOpen_Ohat (E : Type) [Field E] [NumberField E] : IsOpen (Ohat E : Set (GlobalTheory.CuspRep.Af E)) := by sorry
