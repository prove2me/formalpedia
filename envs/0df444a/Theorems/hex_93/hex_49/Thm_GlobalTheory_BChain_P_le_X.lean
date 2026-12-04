-- Prove2me | Theorems.hex_93.hex_49.Thm_GlobalTheory_BChain_P_le_X
-- name    : GlobalTheory.BChain.P_le_X
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:54:31.99874+00:00
-- url     : https://prove2.me/theorems/93498b5c-116d-53de-9390-c68ea3b44fae
-- title:
--   BChain: P le X
-- statement:
--   The BChain construction uses the P le X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AinfSquareZeroFrameReflTransGenCyclicChain.lean#L173-L177
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AinfSquareZeroFrameReflTransGenCyclicChain.lean#L173-L177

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
  (hker : RingHom.ker (fontaineTheta O p) = span {xi ε})
  (hnzd : ∀ y : Ainf p O, y * xi ε = 0 → y = 0)
  (hμ : fontaineTheta O p (mu ε) = 0)

theorem GlobalTheory.BChain.P_le_X : span {(p : Ainf p O), mu ε} ≤ span {(p : Ainf p O), xi ε} := by sorry
