-- Prove2me | Theorems.hex_b9.hex_36.Thm_GlobalTheory_PerfdLat_HodgeTateBal_isUnit_lieVal
-- name    : GlobalTheory.PerfdLat.HodgeTateBal.isUnit_lieVal
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T22:39:02.11065+00:00
-- url     : https://prove2.me/theorems/b93613f9-026d-5009-b395-f3ca196f31c3
-- title:
--   Hodge Tate Bal: is Unit lie Val
-- statement:
--   The Hodge Tate Bal construction uses the is Unit lie Val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InjectiveOfCompEqSmul.lean#L88-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InjectiveOfCompEqSmul.lean#L88-L95

import Mathlib
import Definitions.hex_28.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrismaticDieudonnePerfdIff
import Definitions.hex_6b.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InjectiveOfCompEqSmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory WittVector GlobalTheory GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.Published GlobalTheory.PerfdLat
open scoped ChangeOfRings Pointwise
open GlobalTheory GlobalTheory.PerfdLat GlobalTheory.PerfdLat.HodgeTateBal
variable {p : ℕ} [Fact p.Prime]
variable (D : PrismData p) {S : CycPerfd p}

theorem GlobalTheory.PerfdLat.HodgeTateBal.isUnit_lieVal (S : CycPerfd p) : IsUnit (lieVal D S) := by sorry
