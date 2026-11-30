-- Prove2me | Theorems.hex_be.hex_82.Thm_GlobalTheory_HermCount_card_res
-- name    : GlobalTheory.HermCount.card_res
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-30T15:26:11.657141+00:00
-- url     : https://prove2.me/theorems/be8213a1-4433-57e9-a9ca-67149971ed5c
-- title:
--   Herm Count: card res
-- statement:
--   The Herm Count construction uses the card res property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CardHermiteDataPowerQ.lean#L9-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CardHermiteDataPowerQ.lean#L9-L16

import Mathlib
import Definitions.hex_9c.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IwasawaExponentHnfGL
import Definitions.hex_32.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardHermiteDataPowerQ
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory.Automorphic GLnLocal Iwasawa
open scoped ValuativeRel
open GlobalTheory GlobalTheory.HermCount

theorem GlobalTheory.HermCount.card_res (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (t : ℕ) :
    Nat.card (Res F t) = Spherical.qF F ^ t := by sorry
