-- Prove2me | Theorems.hex_9c.hex_ab.Thm_P2M_GlobalTheory_UPel_HT_WPart_WPartOf___E_e6ea59cb1c4a
-- name    : P2M_GlobalTheory_UPel_HT_WPart_WPartOf___E_e6ea59cb1c4a
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T05:53:00.585493+00:00
-- url     : https://prove2.me/theorems/9cab3495-59c4-5247-9629-171f8576f093
-- title:
--   P2 M Global Theory UPel HT WPart WPart Of   E e6ea59cb1c4a: P2 M Global Theory UPel HT WPart WPart Of   E e6ea59cb1c4a
-- statement:
--   The P2 M Global Theory UPel HT WPart WPart Of   E e6ea59cb1c4a construction uses the P2 M Global Theory UPel HT WPart WPart Of   E e6ea59cb1c4a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/IsCompletionAt.lean#L107-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/IsCompletionAt.lean#L107-L107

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
variable {D : Datum p} {Ow : Type} [CommRing Ow] [Algebra ℤ_[p] Ow] {b : Base D Ow} {i₀ : Fin D.a}
open GlobalTheory.UPel.HT.WPart.WPartOf
variable {πw : WProj D b i₀} {T : Type} [CommRing T] [Algebra Ow T] {A : Over (Sp T)} [GrpObj A]
  [IsCommMonObj A] {a : Out.RingAct A D.O} {H : VarpiDivModule p Ow T}

theorem P2M_GlobalTheory_UPel_HT_WPart_WPartOf___E_e6ea59cb1c4a (w : WPartOf πw A a H) : πw.π w.E = unitE Ow D.m := by sorry

alias «GlobalTheory».«UPel».«HT».«WPart».«WPartOf».«π_E» := P2M_GlobalTheory_UPel_HT_WPart_WPartOf___E_e6ea59cb1c4a
