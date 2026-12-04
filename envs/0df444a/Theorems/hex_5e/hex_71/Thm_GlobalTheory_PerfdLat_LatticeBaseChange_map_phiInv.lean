-- Prove2me | Theorems.hex_5e.hex_71.Thm_GlobalTheory_PerfdLat_LatticeBaseChange_map_phiInv
-- name    : GlobalTheory.PerfdLat.LatticeBaseChange.map_phiInv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T21:11:02.547081+00:00
-- url     : https://prove2.me/theorems/5e71e937-f153-58b6-b5c3-642e3065a834
-- title:
--   Lattice Base Change: map phi Inv
-- statement:
--   The Lattice Base Change construction uses the map phi Inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqZeroOfThetaPhiInv.lean#L69-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqZeroOfThetaPhiInv.lean#L69-L75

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

theorem GlobalTheory.PerfdLat.LatticeBaseChange.map_phiInv (h : S.Over S' α) (n : ℕ) (a : Ainf p S.R) :
    α ((phiInv p S.R)^[n] a) = (phiInv p S'.R)^[n] (α a) := by sorry
