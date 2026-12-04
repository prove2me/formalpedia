-- Prove2me | Theorems.hex_64.hex_74.Thm_P2M_GlobalTheory_PerfdLat_HodgeTateBal_eq_zero_of_theta_phiInv__976a88dceef0
-- name    : P2M_GlobalTheory_PerfdLat_HodgeTateBal_eq_zero_of_theta_phiInv__976a88dceef0
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:02:12.237365+00:00
-- url     : https://prove2.me/theorems/6474b4b3-9642-5c50-ac71-27f58b87afe7
-- title:
--   P2 M Global Theory Perfd Lat Hodge Tate Bal eq zero of theta phi Inv  976a88dceef0: P2 M Global Theory Perfd Lat Hodge Tate Bal eq zero of theta phi Inv  976a88dceef0
-- statement:
--   The P2 M Global Theory Perfd Lat Hodge Tate Bal eq zero of theta phi Inv  976a88dceef0 construction uses the P2 M Global Theory Perfd Lat Hodge Tate Bal eq zero of theta phi Inv  976a88dceef0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InjectiveOfCompEqSmul.lean#L36-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InjectiveOfCompEqSmul.lean#L36-L66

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

theorem P2M_GlobalTheory_PerfdLat_HodgeTateBal_eq_zero_of_theta_phiInv__976a88dceef0 (S : CycPerfd p) (a : Ainf p S.R)
    (h : ∀ n, fontaineTheta S.R p ((phiInv p S.R)^[n + 1] a) = 0) : a = 0 := by sorry

alias «GlobalTheory».«PerfdLat».«HodgeTateBal».«eq_zero_of_theta_phiInv'» := P2M_GlobalTheory_PerfdLat_HodgeTateBal_eq_zero_of_theta_phiInv__976a88dceef0
