-- Prove2me | Theorems.hex_9e.hex_ec.Thm_GlobalTheory_PerfdLat_LatticeBaseChange_mem_H_iff
-- name    : GlobalTheory.PerfdLat.LatticeBaseChange.mem_H_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T22:38:45.206503+00:00
-- url     : https://prove2.me/theorems/9eec54fb-1228-5f14-8b57-d688efca3dff
-- title:
--   Lattice Base Change: mem H iff
-- statement:
--   The Lattice Base Change construction uses the mem H iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqZeroOfThetaPhiInv.lean#L130-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqZeroOfThetaPhiInv.lean#L130-L144

import Mathlib
import Definitions.hex_28.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrismaticDieudonnePerfdIff
import Definitions.hex_5b.hex_45.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__BaseChangeClauseInhabited_ea626e8b773844a4
import Definitions.hex_36.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfThetaPhiInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory WittVector GlobalTheory GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.Published GlobalTheory.PerfdLat
open scoped ChangeOfRings Pointwise
open GlobalTheory GlobalTheory.PerfdLat GlobalTheory.PerfdLat.LatticeBaseChange
variable {p : ℕ} [Fact p.Prime]
variable (D : PrismData p) {S S' : CycPerfd p} [Algebra S.R S'.R] {α : Ainf p S.R →+* Ainf p S'.R}

theorem GlobalTheory.PerfdLat.LatticeBaseChange.mem_H_iff {G : PDivGroup p S.R} (c : ConstTate (eps S) G) (n : ℕ) (u : S.R)
    (hu : zeta S.ε 1 - 1 = (zeta S.ε (n + 1) - 1) * u) (x : Fin G.height → S.R) :
    x ∈ H D c n ↔ ∃ m, ∀ j, u * fontaineTheta S.R p ((phiInv p S.R)^[n + 1] (coord D c m j)) = x j := by sorry
