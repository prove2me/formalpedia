-- Prove2me | Theorems.hex_d5.hex_7f.Thm_GlobalTheory_PerfdLat_PrismData_mem_Fil
-- name    : GlobalTheory.PerfdLat.PrismData.mem_Fil
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T09:12:20.851619+00:00
-- url     : https://prove2.me/theorems/d57f8142-74b6-5e2d-9d27-c4f6fbfee16c
-- title:
--   Prism Data: mem Fil
-- statement:
--   The Prism Data construction uses the mem Fil property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/PrismaticDieudonnePerfdIff.lean#L527-L533
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/PrismaticDieudonnePerfdIff.lean#L527-L533

import Mathlib
import Definitions.hex_11.hex_17.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PrismaticDieudonnePerfd_e5b6444a9195bfaf
import Definitions.hex_57.hex_10.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__InjectiveOfSmulMemRange_2dd4f395430d1cd0
import Definitions.hex_ab.hex_88.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PadicActionConstInjective
import Definitions.hex_28.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrismaticDieudonnePerfdIff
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
open GlobalTheory GlobalTheory.PerfdLat
open GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.Published
attribute [instance] PrismData.projective PrismData.finite
open scoped Pointwise
variable {p : ℕ} [Fact p.Prime]
variable (D : PrismData p) {S : CycPerfd p}

theorem GlobalTheory.PerfdLat.PrismData.mem_Fil (G : PDivGroup p S.R) (m : D.Cov G) :
    m ∈ D.Fil G ↔ ∃ n, D.φ S G.dual m = frobenius (xi S.ε) • n := by sorry
