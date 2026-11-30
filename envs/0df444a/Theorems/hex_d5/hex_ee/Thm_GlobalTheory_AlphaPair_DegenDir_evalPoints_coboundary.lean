-- Prove2me | Theorems.hex_d5.hex_ee.Thm_GlobalTheory_AlphaPair_DegenDir_evalPoints_coboundary
-- name    : GlobalTheory.AlphaPair.DegenDir.evalPoints_coboundary
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T21:14:32.404142+00:00
-- url     : https://prove2.me/theorems/d5ee4bcf-befb-5e01-a3cc-a4ada51afd53
-- title:
--   Degen Dir: eval Points coboundary
-- statement:
--   The Degen Dir construction uses the eval Points coboundary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/NotNondegenerateOfDegenerateSeriesDirection.lean#L100-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/NotNondegenerateOfDegenerateSeriesDirection.lean#L100-L118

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
variable {R A : Type} [CommRing R] [CommRing A] [Algebra R A] {d : ℕ}

theorem GlobalTheory.AlphaPair.DegenDir.evalPoints_coboundary {F : Fin d → PS R 2 d} (hF : ∀ j, MvPowerSeries.constantCoeff (F j) = 0) {a b : Fin d → A}
    (h : ∀ q : Fin 2 × Fin d, IsNilpotent (![a, b] q.1 q.2)) (f : PS R 1 d) :
    evP ![a, b] (ev (n := 2) ![addOf F (pt R d 0) (pt R d 1)] f - ev (n := 2) ![pt R d 0] f -
      ev (n := 2) ![pt R d 1] f) = evP ![addP F a b] f - evP ![a] f - evP ![b] f := by sorry
