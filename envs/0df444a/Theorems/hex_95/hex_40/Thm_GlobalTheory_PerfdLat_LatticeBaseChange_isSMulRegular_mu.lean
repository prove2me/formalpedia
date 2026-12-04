-- Prove2me | Theorems.hex_95.hex_40.Thm_GlobalTheory_PerfdLat_LatticeBaseChange_isSMulRegular_mu
-- name    : GlobalTheory.PerfdLat.LatticeBaseChange.isSMulRegular_mu
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T22:39:22.887682+00:00
-- url     : https://prove2.me/theorems/9540b2b1-11a8-5ab3-bae2-d7a586e4d24b
-- title:
--   Lattice Base Change: is SMul Regular mu
-- statement:
--   The Lattice Base Change construction uses the is SMul Regular mu property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqZeroOfThetaPhiInv.lean#L46-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqZeroOfThetaPhiInv.lean#L46-L54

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

theorem GlobalTheory.PerfdLat.LatticeBaseChange.isSMulRegular_mu (S : CycPerfd p) : IsSMulRegular (Ainf p S.R) (Sandwich.mu S.ε) := by sorry
