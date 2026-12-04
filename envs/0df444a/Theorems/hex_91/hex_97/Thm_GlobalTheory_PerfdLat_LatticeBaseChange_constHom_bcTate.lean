-- Prove2me | Theorems.hex_91.hex_97.Thm_GlobalTheory_PerfdLat_LatticeBaseChange_constHom_bcTate
-- name    : GlobalTheory.PerfdLat.LatticeBaseChange.constHom_bcTate
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T22:39:16.314472+00:00
-- url     : https://prove2.me/theorems/9197d7ac-6847-5646-8482-0732f2c3183b
-- title:
--   Lattice Base Change: const Hom bc Tate
-- statement:
--   The Lattice Base Change construction uses the const Hom bc Tate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqZeroOfThetaPhiInv.lean#L60-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqZeroOfThetaPhiInv.lean#L60-L62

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

theorem GlobalTheory.PerfdLat.LatticeBaseChange.constHom_bcTate {O : Type} [CommRing O] (O' : Type) [CommRing O'] [Algebra O O'] {G : PDivGroup p O} (t : G.Tate) :
    constHom _ (bcTate O' (constGen p O)) ≫ baseChangeMap O' (constHom G t) = constHom _ (bcTate O' t) := by sorry
