-- Prove2me | Theorems.hex_6a.hex_53.Thm_GlobalTheory_DieudonneSandwich_equivFun_semilinear
-- name    : GlobalTheory.DieudonneSandwich.equivFun_semilinear
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T13:28:50.260955+00:00
-- url     : https://prove2.me/theorems/6a533304-2e74-5395-9e11-b5295e79b73d
-- title:
--   Dieudonne Sandwich: equiv Fun semilinear
-- statement:
--   The Dieudonne Sandwich construction uses the equiv Fun semilinear property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HodgeTateSandwichOfPrismaticDieudonne.lean#L17-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HodgeTateSandwichOfPrismaticDieudonne.lean#L17-L26

import Mathlib
import Definitions.hex_88.hex_c8.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_EpsilonPairingZeta
import Definitions.hex_57.hex_10.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__InjectiveOfSmulMemRange_2dd4f395430d1cd0
import Definitions.hex_d5.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FontaineAinfLocalDomainXiAdicOrder
import Definitions.hex_14.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmulMemRange
import Definitions.hex_57.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeTateSandwichOfPrismaticDieudonne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open WittVector Ideal Matrix CategoryTheory Function
open GlobalTheory GlobalTheory.DieudonneSandwich
open GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta

theorem GlobalTheory.DieudonneSandwich.equivFun_semilinear {R S X Y n m : Type*} [CommRing R] [CommRing S] [AddCommGroup X]
    [Module R X] [AddCommGroup Y] [Module S Y] [Fintype n] [Fintype m] {σ : R →+* S}
    (f : X →ₛₗ[σ] Y) (bx : Module.Basis n R X) (bz : Module.Basis m S Y) (x : X) :
    bz.equivFun (f x) = (Matrix.of fun i j => bz.repr (f (bx j)) i) *ᵥ (σ ∘ bx.equivFun x) := by sorry
