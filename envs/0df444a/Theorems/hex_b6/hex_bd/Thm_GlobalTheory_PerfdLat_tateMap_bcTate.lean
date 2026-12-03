-- Prove2me | Theorems.hex_b6.hex_bd.Thm_GlobalTheory_PerfdLat_tateMap_bcTate
-- name    : GlobalTheory.PerfdLat.tateMap_bcTate
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T09:10:00.789212+00:00
-- url     : https://prove2.me/theorems/b6bde2cb-1b3c-51c0-b11f-c1ad0959cfa7
-- title:
--   Perfd Lat: tate Map bc Tate
-- statement:
--   The Perfd Lat construction uses the tate Map bc Tate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/PrismaticDieudonnePerfdIff.lean#L177-L179
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/PrismaticDieudonnePerfdIff.lean#L177-L179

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
variable (O' : Type) [CommRing O'] [Algebra O O'] {G : PDivGroup p O}

theorem GlobalTheory.PerfdLat.tateMap_bcTate {H : PDivGroup p O} (f : G ⟶ H) (t : G.Tate) :
    tateMap _ _ O' (baseChangeMap O' f) (bcTate O' t) = bcTate O' (tateMap G H O f t) := by sorry
