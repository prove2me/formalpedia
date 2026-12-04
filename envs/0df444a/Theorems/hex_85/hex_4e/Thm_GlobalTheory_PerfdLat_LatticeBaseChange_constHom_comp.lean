-- Prove2me | Theorems.hex_85.hex_4e.Thm_GlobalTheory_PerfdLat_LatticeBaseChange_constHom_comp
-- name    : GlobalTheory.PerfdLat.LatticeBaseChange.constHom_comp
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T21:23:16.458623+00:00
-- url     : https://prove2.me/theorems/854e033d-81e7-5e38-b19a-a6a2cb4f967b
-- title:
--   Lattice Base Change: const Hom comp
-- statement:
--   The Lattice Base Change construction uses the const Hom comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqZeroOfThetaPhiInv.lean#L56-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqZeroOfThetaPhiInv.lean#L56-L58

import Mathlib
import Definitions.hex_28.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrismaticDieudonnePerfdIff
import Definitions.hex_5b.hex_45.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__BaseChangeClauseInhabited_ea626e8b773844a4
import Definitions.hex_36.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfThetaPhiInv
import Theorems.hex_bb.hex_a1.Thm_GlobalTheory_PerfdLat_ConstTate_constHom_comp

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

theorem GlobalTheory.PerfdLat.LatticeBaseChange.constHom_comp {O : Type} [CommRing O] {G H : PDivGroup p O} (t : G.Tate) (f : G ⟶ H) :
    constHom G t ≫ f = constHom H (tateMap G H O f t) := by sorry
