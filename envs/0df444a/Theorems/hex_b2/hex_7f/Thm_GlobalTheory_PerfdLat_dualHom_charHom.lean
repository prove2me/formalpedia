-- Prove2me | Theorems.hex_b2.hex_7f.Thm_GlobalTheory_PerfdLat_dualHom_charHom
-- name    : GlobalTheory.PerfdLat.dualHom_charHom
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T09:13:49.574325+00:00
-- url     : https://prove2.me/theorems/b27fad34-f3c4-5a9f-b1b8-6bf000b2286b
-- title:
--   Perfd Lat: dual Hom char Hom
-- statement:
--   The Perfd Lat construction uses the dual Hom char Hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/PrismaticDieudonnePerfdIff.lean#L125-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/PrismaticDieudonnePerfdIff.lean#L125-L129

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
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O]

theorem GlobalTheory.PerfdLat.dualHom_charHom (G : PDivGroup p O) (χ : G.dual.Tate) :
    dualHom G (PDivGroup.mu p O) (charHom G χ) = constHom G.dual χ := by sorry
