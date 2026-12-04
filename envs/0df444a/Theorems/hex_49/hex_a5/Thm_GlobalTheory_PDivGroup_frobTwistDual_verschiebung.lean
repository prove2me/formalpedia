-- Prove2me | Theorems.hex_49.hex_a5.Thm_GlobalTheory_PDivGroup_frobTwistDual_verschiebung
-- name    : GlobalTheory.PDivGroup.frobTwistDual_verschiebung
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T09:56:21.108323+00:00
-- url     : https://prove2.me/theorems/49a5509d-5a5f-574f-a656-c887171073ac
-- title:
--   PDiv Group: frob Twist Dual verschiebung
-- statement:
--   The PDiv Group construction uses the frob Twist Dual verschiebung property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrobTwistBaseChangeHomApp.lean#L246-L253
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrobTwistBaseChangeHomApp.lean#L246-L253

import Mathlib
import Definitions.hex_fa.hex_39.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToBaseChangePtsBijective
import Definitions.hex_28.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrismaticDieudonnePerfdIff
import Definitions.hex_ad.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsFrobGBaseChange
import Definitions.hex_f6.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobTwistBaseChangeHomApp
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
open TensorProduct Coalgebra Bialgebra WithConv CategoryTheory
open GlobalTheory
open GlobalTheory.PDivGroup
open PDiv
variable {p : ℕ} [Fact p.Prime] {R S : Type} [CommRing R] [CommRing S] (h : (p : R) = 0)
  (G : PDivGroup p R) {H K : PDivGroup p R}
variable {G}

theorem GlobalTheory.PDivGroup.frobTwistDual_verschiebung (n : ℕ) (χ : CartierDual R (G.A n)) (a : G.A n) :
    ((frobTwistDual h G).hom.app n ((frobProj h G.dual).app n χ)).ofConv
      ((verschiebung h G).app n a) = (χ ^ p) a := by sorry
