-- Prove2me | Theorems.hex_99.hex_53.Thm_GlobalTheory_DieudonneSandwich_sandwichAt_of_covariant
-- name    : GlobalTheory.DieudonneSandwich.sandwichAt_of_covariant
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T22:54:01.895146+00:00
-- url     : https://prove2.me/theorems/9953ae27-dc89-5b69-9965-eadffb32a1b5
-- title:
--   Dieudonne Sandwich: sandwich At of covariant
-- statement:
--   The Dieudonne Sandwich construction uses the sandwich At of covariant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HodgeTateSandwichOfPrismaticDieudonne.lean#L138-L313
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HodgeTateSandwichOfPrismaticDieudonne.lean#L138-L313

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

theorem GlobalTheory.DieudonneSandwich.sandwichAt_of_covariant {C : Type} [Field C] [IsAlgClosed C] [CharZero C]
    {v : Valuation C NNReal} [Algebra O C] (hv : v.Integers O) [IsDomain O] {ε : PreTilt O p}
    (hε : IsPrimitiveSystem ε) (hcov : CovariantDieudonneAt ε) : HodgeTateSandwichAt hε := by sorry
