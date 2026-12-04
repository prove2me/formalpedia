-- Prove2me | Theorems.hex_a0.hex_e9.Thm_GlobalTheory_BChain_theta_rep
-- name    : GlobalTheory.BChain.theta_rep
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T21:26:57.437247+00:00
-- url     : https://prove2.me/theorems/a0e9a055-0d04-5950-b173-2efa350343c8
-- title:
--   BChain: theta rep
-- statement:
--   The BChain construction uses the theta rep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AinfSquareZeroFrameReflTransGenCyclicChain.lean#L164-L165
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AinfSquareZeroFrameReflTransGenCyclicChain.lean#L164-L165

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
include hμ

theorem GlobalTheory.BChain.theta_rep (x y : Ainf p O) : F.θ (F.a x + F.τ * F.a y) = fontaineTheta O p x := by sorry
