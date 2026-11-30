-- Prove2me | Theorems.hex_cc.hex_45.Thm_GlobalTheory_EtC_isExcisionNbhd_trans
-- name    : GlobalTheory.EtC.isExcisionNbhd_trans
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:17:09.530324+00:00
-- url     : https://prove2.me/theorems/cc45c82f-6f41-5038-b013-0a22a166f3e0
-- title:
--   Et C: is Excision Nbhd trans
-- statement:
--   The Et C construction uses the is Excision Nbhd trans property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsExcisionNbhdTrans.lean#L8-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsExcisionNbhdTrans.lean#L8-L32

import Mathlib
import Definitions.hex_4c.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsExcisionNbhdSelf
import Definitions.hex_cb.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsExcisionNbhdTrans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.EtC
open GlobalTheory GlobalTheory.EtC

theorem GlobalTheory.EtC.isExcisionNbhd_trans :
    ∀ (A A' A'' : Type) [CommRing A] [CommRing A'] [CommRing A''] [Algebra A A'] [Algebra A' A''] [Algebra A A'']
      [IsScalarTower A A' A''] (h : A), IsExcisionNbhd A A' h → IsExcisionNbhd A' A'' (algebraMap A A' h) →
        IsExcisionNbhd A A'' h := by sorry
