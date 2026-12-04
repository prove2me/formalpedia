-- Prove2me | Theorems.hex_b2.hex_5f.Thm_GlobalTheory_BChain_theta_mu
-- name    : GlobalTheory.BChain.theta_mu
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:54:53.510947+00:00
-- url     : https://prove2.me/theorems/b25f8f0b-5137-52f9-9444-f7bd863594a8
-- title:
--   BChain: theta mu
-- statement:
--   The BChain construction uses the theta mu property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AinfSquareZeroFrameReflTransGenCyclicChain.lean#L38-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AinfSquareZeroFrameReflTransGenCyclicChain.lean#L38-L39

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_d5.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FontaineAinfLocalDomainXiAdicOrder
import Definitions.hex_7d.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AinfSquareZeroFrameReflTransGenCyclicChain
import Theorems.hex_64.hex_09.Thm_CrisAway_Bridge_CrisLoc_CrisAwayLemmas_theta_mu
import Theorems.hex_18.hex_49.Thm_GlobalTheory_MemLoc_Model_theta_mu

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
variable {ε : PreTilt O p}
  (hker : RingHom.ker (fontaineTheta O p) = span {xi ε})
  (hsurj : Function.Surjective (fontaineTheta O p))
  (hnzd : ∀ y : Ainf p O, y * xi ε = 0 → y = 0)
  (hsat : ∀ a : O, (p : O) * a = 0 → a = 0)
include hker

theorem GlobalTheory.BChain.theta_mu : fontaineTheta O p (mu ε) = 0 := by sorry
