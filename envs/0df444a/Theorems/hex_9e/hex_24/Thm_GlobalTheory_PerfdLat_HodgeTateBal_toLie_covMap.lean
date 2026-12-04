-- Prove2me | Theorems.hex_9e.hex_24.Thm_GlobalTheory_PerfdLat_HodgeTateBal_toLie_covMap
-- name    : GlobalTheory.PerfdLat.HodgeTateBal.toLie_covMap
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T22:39:08.724094+00:00
-- url     : https://prove2.me/theorems/9e24c535-f4b3-55c0-bdd1-9d47b89d6d5d
-- title:
--   Hodge Tate Bal: to Lie cov Map
-- statement:
--   The Hodge Tate Bal construction uses the to Lie cov Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InjectiveOfCompEqSmul.lean#L80-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InjectiveOfCompEqSmul.lean#L80-L84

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

theorem GlobalTheory.PerfdLat.HodgeTateBal.toLie_covMap (G H : PDivGroup p S.R) (f : G ⟶ H) (m : D.Cov G) :
    D.toLie H (D.covMap G H f m) = lieMap G H f (D.toLie G m) := by sorry
