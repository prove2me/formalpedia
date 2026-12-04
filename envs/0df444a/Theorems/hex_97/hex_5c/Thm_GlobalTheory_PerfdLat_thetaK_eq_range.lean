-- Prove2me | Theorems.hex_97.hex_5c.Thm_GlobalTheory_PerfdLat_thetaK_eq_range
-- name    : GlobalTheory.PerfdLat.thetaK_eq_range
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T21:29:10.331145+00:00
-- url     : https://prove2.me/theorems/975c5c6a-874c-5a26-9d15-cd3bf23a200a
-- title:
--   Perfd Lat: theta K eq range
-- statement:
--   The Perfd Lat construction uses the theta K eq range property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProjectiveRangeOfCompEqSmul.lean#L92-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProjectiveRangeOfCompEqSmul.lean#L92-L99

import Mathlib
import Definitions.hex_28.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrismaticDieudonnePerfdIff
import Definitions.hex_8b.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveRangeOfCompEqSmul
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
open CategoryTheory WittVector TensorProduct
open GlobalTheory GlobalTheory.PerfdLat
open GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.Published
open scoped Pointwise
variable {p : ℕ} [Fact p.Prime]
variable (D : PrismData p) {S : CycPerfd p} {G : PDivGroup p S.R} (c : ConstTate (eps S) G)

theorem GlobalTheory.PerfdLat.thetaK_eq_range (n : ℕ) : thetaK D c n = LinearMap.range ((piMap (thetaPhiInv S n) _).comp (coord D c)) := by sorry
