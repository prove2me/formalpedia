-- Prove2me | Theorems.hex_bb.hex_a1.Thm_GlobalTheory_PerfdLat_ConstTate_constHom_comp
-- name    : GlobalTheory.PerfdLat.ConstTate.constHom_comp
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T09:10:37.270018+00:00
-- url     : https://prove2.me/theorems/bba14cd4-0136-5810-a473-3da7e97760d7
-- title:
--   Const Tate: const Hom comp
-- statement:
--   The Const Tate construction uses the const Hom comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/PrismaticDieudonnePerfdIff.lean#L226-L229
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/PrismaticDieudonnePerfdIff.lean#L226-L229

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
open GlobalTheory.PerfdLat.ConstTate
variable {ε : (PDivGroup.mu p O).Tate} {G : PDivGroup p O}
variable (c : ConstTate ε G)

theorem GlobalTheory.PerfdLat.ConstTate.constHom_comp (i j : Fin G.height) : constHom G (c.t i) ≫ charHom G (c.t' j) =
    if i = j then constHom (PDivGroup.mu p O) ε else 0 := by sorry
