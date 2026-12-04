-- Prove2me | Theorems.hex_80.hex_98.Thm_GlobalTheory_PerfdLat_OmegaProj_mu_regular
-- name    : GlobalTheory.PerfdLat.OmegaProj.mu_regular
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T21:12:22.921171+00:00
-- url     : https://prove2.me/theorems/80981ca1-47d8-5414-8cd5-8b2e530615be
-- title:
--   Omega Proj: mu regular
-- statement:
--   The Omega Proj construction uses the mu regular property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PerfectoidLatticeSurjectiveProjection.lean#L48-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PerfectoidLatticeSurjectiveProjection.lean#L48-L56

import Mathlib
import Definitions.hex_28.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrismaticDieudonnePerfdIff
import Definitions.hex_8b.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveRangeOfCompEqSmul
import Definitions.hex_6b.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InjectiveOfCompEqSmul
import Definitions.hex_76.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PerfectoidLatticeSurjectiveProjection
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory WittVector GlobalTheory GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.Published GlobalTheory.PerfdLat
open scoped ChangeOfRings Pointwise
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PerfdLat GlobalTheory.PerfdLat.OmegaProj
variable {p : ℕ} [Fact p.Prime]

theorem GlobalTheory.PerfdLat.OmegaProj.mu_regular (S : CycPerfd p) : IsSMulRegular (Ainf p S.R) (Sandwich.mu S.ε) := by sorry
