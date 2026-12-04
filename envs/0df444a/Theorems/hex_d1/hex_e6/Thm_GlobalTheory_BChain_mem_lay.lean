-- Prove2me | Theorems.hex_d1.hex_e6.Thm_GlobalTheory_BChain_mem_lay
-- name    : GlobalTheory.BChain.mem_lay
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:54:37.244854+00:00
-- url     : https://prove2.me/theorems/d1e6d1da-9005-5a58-bcee-8dddfbd3bc8b
-- title:
--   BChain: mem lay
-- statement:
--   The BChain construction uses the mem lay property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AinfSquareZeroFrameReflTransGenCyclicChain.lean#L131-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AinfSquareZeroFrameReflTransGenCyclicChain.lean#L131-L139

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_d5.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FontaineAinfLocalDomainXiAdicOrder
import Definitions.hex_7d.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AinfSquareZeroFrameReflTransGenCyclicChain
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
open WittVector Ideal
open GlobalTheory GlobalTheory.BChain
open GlobalTheory.Sandwich GlobalTheory.QLog
variable {p : ℕ} [hp : Fact p.Prime] {O : Type} [CommRing O] [Fact ¬IsUnit (p : O)]
  [IsAdicComplete (span {(p : O)}) O]
variable {ε : PreTilt O p} (F : BFrame ε)

theorem GlobalTheory.BChain.mem_lay {I J : Ideal (Ainf p O)} (h : I ≤ J) (hI : span {(p : Ainf p O), mu ε} ≤ I)
    (x y : Ainf p O) : F.a x + F.τ * F.a y ∈ lay F I J h ↔ x ∈ I ∧ y ∈ J := by sorry
