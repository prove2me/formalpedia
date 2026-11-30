-- Prove2me | Theorems.hex_a3.hex_41.Thm_GlobalTheory_LKRes_glPiEquiv_mem_iff
-- name    : GlobalTheory.LKRes.glPiEquiv_mem_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T20:45:53.831394+00:00
-- url     : https://prove2.me/theorems/a341dd3c-ea03-4162-9eeb-647bafdf900a
-- title:
--   LKRes: gl Pi Equiv mem iff
-- statement:
--   The LKRes construction uses the gl Pi Equiv mem iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GlPiEquivSymmContinuous.lean#L68-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GlPiEquivSymmContinuous.lean#L68-L77

import Mathlib
import Definitions.hex_37.hex_61.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ShiftTw
import Definitions.hex_0b.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlPiEquivSymmContinuous
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.LKRes
open GlobalTheory GlobalTheory.LKRes

theorem GlobalTheory.LKRes.glPiEquiv_mem_iff {R S : Type} [CommRing R] [CommRing S] (d n : ℕ) (e : R ≃+* (Fin (d + 1) → S))
    (A : Subring R) (B : Subring S) (hAB : ∀ x : R, x ∈ A ↔ ∀ i, e x i ∈ B) (g : GL (Fin n) R) :
    g ∈ (GeneralLinearGroup.map (n := Fin n) A.subtype).range ↔
      ∀ i, glPiEquiv d n e g i ∈ (GeneralLinearGroup.map (n := Fin n) B.subtype).range := by sorry
