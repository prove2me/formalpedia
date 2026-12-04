-- Prove2me | Theorems.hex_4c.hex_dd.Thm_GlobalTheory_PerfdLat_HodgeTateBal_theta_coord_mul
-- name    : GlobalTheory.PerfdLat.HodgeTateBal.theta_coord_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T22:39:05.029176+00:00
-- url     : https://prove2.me/theorems/4cdde548-03d9-553c-bdbf-baa4b9e01302
-- title:
--   Hodge Tate Bal: theta coord mul
-- statement:
--   The Hodge Tate Bal construction uses the theta coord mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InjectiveOfCompEqSmul.lean#L99-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InjectiveOfCompEqSmul.lean#L99-L105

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
variable {G : PDivGroup p S.R} (c : ConstTate (eps S) G)

theorem GlobalTheory.PerfdLat.HodgeTateBal.theta_coord_mul (m : D.Cov G) (j : Fin G.height) :
    fontaineTheta S.R p (coord D c m j) * lieVal D S = c.alDual (D.toLie G m) j := by sorry
