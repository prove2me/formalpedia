-- Prove2me | Theorems.hex_49.hex_12.Thm_GlobalTheory_AlphaPair_DegenDir_pt_mult
-- name    : GlobalTheory.AlphaPair.DegenDir.pt_mult
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T21:14:31.889534+00:00
-- url     : https://prove2.me/theorems/4912d33d-1460-5a74-bca3-87d41b078d99
-- title:
--   Degen Dir: pt mult
-- statement:
--   The Degen Dir construction uses the pt mult property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/NotNondegenerateOfDegenerateSeriesDirection.lean#L127-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/NotNondegenerateOfDegenerateSeriesDirection.lean#L127-L132

import Mathlib
import Definitions.hex_ca.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_CubWeilOfInjective
import Definitions.hex_01.hex_12.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_AddPCvOfAddMod
import Definitions.hex_34.hex_51.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_EvalPowerSeriesEqOneOfTwoAxesStatement
import Definitions.hex_64.hex_75.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_EvPFirstOrderOfEqOne
import Definitions.hex_e3.hex_28.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_NotNondegenerateOfDegenerateSeriesDirection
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ (PS ev pt addOf)
open ReciprocityTheory.PGsh.Be2 (nEval)
open GlobalTheory.UU (CubWeil)
attribute [local instance] Over.cartesianMonoidalCategory
open Formalism.L2.FormalSeriesBounds IsLocalRing GlobalTheory.AlphaPair
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.AlphaPair GlobalTheory.AlphaPair.DegenDir
variable {S : Scheme.{0}} {Ω : Type} [Field Ω] {s : Sp Ω ⟶ S} {G : Over S} [GrpObj G] {d : ℕ}
  {F : Fin d → PS Ω 2 d} {P : PtFam s G d}

theorem GlobalTheory.AlphaPair.DegenDir.pt_mult (hF : ∀ j, MvPowerSeries.constantCoeff (F j) = 0) (hL : IsPtLaw s G F P) {A : Type} [CommRing A]
    [Algebra Ω A] {a : Fin d → A} (ha : ∀ j, IsNilpotent (a j)) (i : ℕ) : P A (mult F a i) = P A a ^ i := by sorry
