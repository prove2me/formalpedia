-- Prove2me | Theorems.hex_7e.hex_f1.Thm_P2M_GlobalTheory_RingChain_Examples__exists_rChain_48286a15cbd0
-- name    : P2M_GlobalTheory_RingChain_Examples__exists_rChain_48286a15cbd0
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T18:45:10.57666+00:00
-- url     : https://prove2.me/theorems/7ef149bc-0ec1-5399-87e6-ff3478c2f338
-- title:
--   P2 M Global Theory Ring Chain Examples  exists r Chain 48286a15cbd0: P2 M Global Theory Ring Chain Examples  exists r Chain 48286a15cbd0
-- statement:
--   The P2 M Global Theory Ring Chain Examples  exists r Chain 48286a15cbd0 construction uses the P2 M Global Theory Ring Chain Examples  exists r Chain 48286a15cbd0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRingRChain.lean#L210-L275
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRingRChain.lean#L210-L275

import Mathlib
import Definitions.hex_28.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrismaticDieudonnePerfdIff
import Definitions.hex_76.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDvrPowEqPrime
import Definitions.hex_d0.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRingRChain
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
open CategoryTheory WittVector
open scoped TensorProduct Pointwise ChangeOfRings
open GlobalTheory GlobalTheory.RingChain
open GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.Published GlobalTheory.PerfdLat
open GlobalTheory.RingChain.Examples₂
variable {A : Type} [CommRing A]

theorem P2M_GlobalTheory_RingChain_Examples__exists_rChain_48286a15cbd0 [IsDomain A] (p : ℕ) [Fact p.Prime] (o : ℕ) (ϖ : A) (h0 : ϖ ≠ 0)
    (hu : Associated (ϖ ^ (p ^ (o + 1) * (p - 1))) (p : A)) :
    ∃ C : RChain p A 1 o (ϖ ^ p ^ (o + 1)) (fun n => ϖ ^ (p ^ (o - n) * (p - 1))) A PUnit,
      ∀ n, C.L n = line (ϖ ^ (p ^ (o + 1) - p ^ (o + 1 - n))) := by sorry

alias «GlobalTheory».«RingChain».«Examples₂».«exists_rChain» := P2M_GlobalTheory_RingChain_Examples__exists_rChain_48286a15cbd0
