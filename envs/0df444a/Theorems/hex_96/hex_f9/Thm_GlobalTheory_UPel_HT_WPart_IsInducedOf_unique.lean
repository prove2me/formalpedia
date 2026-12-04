-- Prove2me | Theorems.hex_96.hex_f9.Thm_GlobalTheory_UPel_HT_WPart_IsInducedOf_unique
-- name    : GlobalTheory.UPel.HT.WPart.IsInducedOf.unique
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T01:05:38.251643+00:00
-- url     : https://prove2.me/theorems/96f97cee-3e14-5ee0-ab06-b79f18849260
-- title:
--   Is Induced Of: unique
-- statement:
--   The Is Induced Of construction uses the unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/IsCompletionAt.lean#L150-L154
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/IsCompletionAt.lean#L150-L154

import Mathlib
import Definitions.hex_c6.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsRankOneIdem
import Definitions.hex_bb.hex_51.Def_Development_AbelianVarietyTheory_Statements_EllipticCurveLevels_RangeOnLieUnitEOne
import Definitions.hex_9e.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorsionTowersOfDivisibleGroup
import Definitions.hex_3f.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsCompletionAt
import Theorems.hex_74.hex_c7.Thm_GlobalTheory_Cartier_SecMaps_unique
import Theorems.hex_00.hex_d6.Thm_GlobalTheory_HasQExpansion_unique
import Theorems.hex_29.hex_46.Thm_GlobalTheory_IsHilbertPoly_unique
import Theorems.hex_66.hex_da.Thm_GlobalTheory_UU_CubWeil_unique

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
variable {D : Datum p} {Ow : Type} [CommRing Ow] [Algebra ℤ_[p] Ow] {b : Base D Ow} {i₀ : Fin D.a}
variable {πw : WProj D b i₀} {T T' : Type} [CommRing T] [Algebra Ow T] [CommRing T'] [Algebra Ow T']
  {σ : T →+* T'}
variable {A : Over (Sp T)} [GrpObj A] [IsCommMonObj A] {A' : Over (Sp T')} [GrpObj A'] [IsCommMonObj A']
  {a : Out.RingAct A D.O} {a' : Out.RingAct A' D.O} {H : VarpiDivModule p Ow T} {H' : VarpiDivModule p Ow T'}

theorem GlobalTheory.UPel.HT.WPart.IsInducedOf.unique {w : WPartOf πw A a H} {w' : WPartOf πw A' a' H'} {φ : A'.left ⟶ A.left}
    {s s' : PDivGroup.SemiHom σ H'.G H.G} (h : IsInducedOf w w' φ s) (h' : IsInducedOf w w' φ s') : s = s' := by sorry
