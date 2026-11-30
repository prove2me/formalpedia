-- Prove2me | Theorems.hex_80.hex_06.Thm_GlobalTheory_DieudonneSandwich_exists_dual_basis
-- name    : GlobalTheory.DieudonneSandwich.exists_dual_basis
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T22:59:42.076525+00:00
-- url     : https://prove2.me/theorems/8006ee02-40c7-4d0a-ae66-2bb712c26e73
-- title:
--   Dieudonne Sandwich: exists dual basis
-- statement:
--   The Dieudonne Sandwich construction uses the exists dual basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HodgeTateSandwichOfPrismaticDieudonne.lean#L103-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HodgeTateSandwichOfPrismaticDieudonne.lean#L103-L122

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

theorem GlobalTheory.DieudonneSandwich.exists_dual_basis [IsDomain O] {ε : PreTilt O p} (hε : IsPrimitiveSystem ε)
    {G : PDivGroup p O} (hG : Bijective (pairing G O).flip) {h : ℕ}
    (e : G.Tate ≃ₗ[ℤ_[p]] (Fin h → ℤ_[p])) :
    ∃ χ : Fin h → G.dual.Tate, (∀ i t, pairing G O t (χ i) = e t i • epsTate hε) ∧
      ∀ χ', χ' = ∑ i, epsPairing hε G (e.symm (Pi.single i 1)) χ' • χ i := by sorry
