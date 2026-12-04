-- Prove2me | Theorems.hex_93.hex_13.Thm_GlobalTheory_PDivGroup_frobTwistDual_frobProj
-- name    : GlobalTheory.PDivGroup.frobTwistDual_frobProj
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T09:55:56.569152+00:00
-- url     : https://prove2.me/theorems/93134170-fa0b-5fbe-9b0d-2486b11f5bcc
-- title:
--   PDiv Group: frob Twist Dual frob Proj
-- statement:
--   The PDiv Group construction uses the frob Twist Dual frob Proj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrobTwistBaseChangeHomApp.lean#L233-L237
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrobTwistBaseChangeHomApp.lean#L233-L237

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

theorem GlobalTheory.PDivGroup.frobTwistDual_frobProj (n : ℕ) (χ : CartierDual R (G.A n)) (a : G.A n) :
    ((frobTwistDual h G).hom.app n ((frobProj h G.dual).app n χ)).ofConv
      ((frobProj h G).app n a) = χ a ^ p := by sorry
