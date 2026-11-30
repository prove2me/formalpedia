-- Prove2me | Theorems.hex_7a.hex_84.Thm_P2M_GlobalTheory_DieudonneSandwich_hodgeTateSandwich_of_prismaticDieudonne__5ca013f64d4b
-- name    : P2M_GlobalTheory_DieudonneSandwich_hodgeTateSandwich_of_prismaticDieudonne__5ca013f64d4b
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:10:13.010932+00:00
-- url     : https://prove2.me/theorems/7a84971c-a4ae-5315-bf3a-ed9aef3e088d
-- title:
--   P2 M Global Theory Dieudonne Sandwich hodge Tate Sandwich of prismatic Dieudonne  5ca013f64d4b: P2 M Global Theory Dieudonne Sandwich hodge Tate Sandwich of prismatic Dieudonne  5ca013f64d4b
-- statement:
--   The P2 M Global Theory Dieudonne Sandwich hodge Tate Sandwich of prismatic Dieudonne  5ca013f64d4b construction uses the P2 M Global Theory Dieudonne Sandwich hodge Tate Sandwich of prismatic Dieudonne  5ca013f64d4b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HodgeTateSandwichOfPrismaticDieudonne.lean#L315-L322
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HodgeTateSandwichOfPrismaticDieudonne.lean#L315-L322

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
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [Fact ¬IsUnit (p : O)]
  [IsAdicComplete (span {(p : O)}) O]

theorem P2M_GlobalTheory_DieudonneSandwich_hodgeTateSandwich_of_prismaticDieudonne__5ca013f64d4b : GlobalTheory.Published.PrismaticDieudonneHodge →
    ∀ (p : ℕ) [Fact p.Prime] (C : Type) [Field C] [IsAlgClosed C] [CharZero C]
      (v : Valuation C NNReal) (O : Type) [CommRing O] [Algebra O C] [Fact ¬IsUnit (p : O)]
      [IsAdicComplete (Ideal.span {(p : O)}) O], v.Integers O → ∀ [IsDomain O] (ε : PreTilt O p)
      (hε : IsPrimitiveSystem ε), HodgeTateSandwichAt hε := by sorry

alias «GlobalTheory».«DieudonneSandwich».«hodgeTateSandwich_of_prismaticDieudonne₂» := P2M_GlobalTheory_DieudonneSandwich_hodgeTateSandwich_of_prismaticDieudonne__5ca013f64d4b
