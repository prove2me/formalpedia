-- Prove2me | Theorems.hex_60.hex_48.Thm_GlobalTheory_PerfdLat_LatticeBaseChange_exists_bc
-- name    : GlobalTheory.PerfdLat.LatticeBaseChange.exists_bc
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T22:39:45.140038+00:00
-- url     : https://prove2.me/theorems/60481be0-e9ed-529e-9565-6261abde2ce7
-- title:
--   Lattice Base Change: exists bc
-- statement:
--   The Lattice Base Change construction uses the exists bc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqZeroOfThetaPhiInv.lean#L100-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqZeroOfThetaPhiInv.lean#L100-L128

import Mathlib
import Definitions.hex_28.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrismaticDieudonnePerfdIff
import Definitions.hex_5b.hex_45.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__BaseChangeClauseInhabited_ea626e8b773844a4
import Definitions.hex_36.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfThetaPhiInv
import Theorems.hex_ba.hex_1d.Thm_GlobalTheory_IsBicharacter_baseChange
import Theorems.hex_f4.hex_9c.Thm_GlobalTheory_IsPerfectBicharacter_baseChange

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

theorem GlobalTheory.PerfdLat.LatticeBaseChange.exists_bc (h : S.Over S' α) (G : PDivGroup p S.R) (c : ConstTate (eps S) G) :
    ∃ bc : D.Cov G →ₛₗ[α] D.Cov (G.baseChange S'.R), Submodule.span (Ainf p S'.R) (Set.range bc) = ⊤ ∧
      ∀ m j, coord D (c.baseChange S'.R (muRoot_eps_of_over h)) (bc m) j = α (coord D c m j) := by sorry
