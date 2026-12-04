-- Prove2me | Theorems.hex_c4.hex_5f.Thm_GlobalTheory_UPel_HT_WPart_IsWCorner_iH_eq
-- name    : GlobalTheory.UPel.HT.WPart.IsWCorner.iH_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T05:46:16.301516+00:00
-- url     : https://prove2.me/theorems/c45f0b12-f47f-5477-a9f8-61b9c2692d06
-- title:
--   Is WCorner: i H eq
-- statement:
--   The Is WCorner construction uses the i H eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/IsCompletionAt.lean#L37-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/IsCompletionAt.lean#L37-L40

import Mathlib
import Definitions.hex_c6.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsRankOneIdem
import Definitions.hex_bb.hex_51.Def_Development_AbelianVarietyTheory_Statements_EllipticCurveLevels_RangeOnLieUnitEOne
import Definitions.hex_9e.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorsionTowersOfDivisibleGroup
import Definitions.hex_3f.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsCompletionAt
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
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped NumberField TensorProduct
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.HT GlobalTheory.UPel.HT.WPart
open GlobalTheory.UPel.HT GlobalTheory.VDiv GlobalTheory.VDefo GlobalTheory.MoritaHT GlobalTheory.IwLevel GlobalTheory.DrinLev.HT IsLocalRing
variable {p : ℕ} [Fact p.Prime]
variable {Λ : Type} [Ring Λ] {Ow : Type} [CommRing Ow] {n : ℕ} [NeZero n] {T : Type} [CommRing T]
  [Algebra Ow T]

theorem GlobalTheory.UPel.HT.WPart.IsWCorner.iH_eq {πw : Λ →+* Matrix (Fin n) (Fin n) Ow} {E : Λ} {G : PDivGroup p T}
    {ρ : PDivGroup.Action Λ G} {H : VarpiDivModule p Ow T} {iH : H.G ⟶ G} {rH : G ⟶ H.G}
    (h : IsWCorner πw E ρ H iH rH) : iH ≫ (ρ E : G ⟶ G) = iH := by sorry
