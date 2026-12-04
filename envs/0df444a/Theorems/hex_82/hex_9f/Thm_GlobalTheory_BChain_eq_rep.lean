-- Prove2me | Theorems.hex_82.hex_9f.Thm_GlobalTheory_BChain_eq_rep
-- name    : GlobalTheory.BChain.eq_rep
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:54:31.47375+00:00
-- url     : https://prove2.me/theorems/829f8bfe-bb3a-5a59-91f8-cc4008396442
-- title:
--   BChain: eq rep
-- statement:
--   The BChain construction uses the eq rep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AinfSquareZeroFrameReflTransGenCyclicChain.lean#L118-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AinfSquareZeroFrameReflTransGenCyclicChain.lean#L118-L129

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

theorem GlobalTheory.BChain.eq_rep {x y x' y' : Ainf p O} (h : F.a x + F.τ * F.a y = F.a x' + F.τ * F.a y') :
    x - x' ∈ span {mu ε} ∧ y - y' ∈ span {(p : Ainf p O), mu ε} := by sorry
