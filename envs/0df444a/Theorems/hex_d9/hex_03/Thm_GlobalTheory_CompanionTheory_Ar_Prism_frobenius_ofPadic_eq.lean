-- Prove2me | Theorems.hex_d9.hex_03.Thm_GlobalTheory_CompanionTheory_Ar_Prism_frobenius_ofPadic_eq
-- name    : GlobalTheory.CompanionTheory.Ar.Prism.frobenius_ofPadic_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T00:48:59.801976+00:00
-- url     : https://prove2.me/theorems/d903d27e-22db-5ba2-8945-d9bb61917af8
-- title:
--   Prism: frobenius of Padic eq
-- statement:
--   The Prism construction uses the frobenius of Padic eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/PublishedTheorems/Divisibility₂/PrismaticFilteredAtOfIntegersAt.lean#L96-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/PublishedTheorems/Divisibility₂/PrismaticFilteredAtOfIntegersAt.lean#L96-L101

import Mathlib
import Definitions.hex_57.hex_10.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__InjectiveOfSmulMemRange_2dd4f395430d1cd0
import Definitions.hex_11.hex_17.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PrismaticDieudonnePerfd_e5b6444a9195bfaf
import Definitions.hex_1d.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SettingInhabited_bf38ba281c486211
import Definitions.hex_a9.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeAtOfPrismaticDieudonneAt
import Definitions.hex_d5.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FontaineAinfLocalDomainXiAdicOrder
import Definitions.hex_67.hex_5d.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Divisibility__PrismaticFilteredAtOfIntegersAt_fd408b36d6932f8b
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
open CategoryTheory WittVector Ideal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Prism
open GlobalTheory GlobalTheory.PDivGroup GlobalTheory.Sandwich
open GlobalTheory.PrismHodge GlobalTheory.Dieudonne GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [Fact ¬IsUnit (p : O)]
  [IsAdicComplete (span {(p : O)}) O]
omit [IsAdicComplete (span {(p : O)}) O]

theorem GlobalTheory.CompanionTheory.Ar.Prism.frobenius_ofPadic_eq (c : ℤ_[p]) :
    (WittVector.frobenius (ofPadic p O c) : Ainf p O) = ofPadic p O c := by sorry
