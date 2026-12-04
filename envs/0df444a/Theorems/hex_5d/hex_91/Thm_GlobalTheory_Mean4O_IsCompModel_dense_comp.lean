-- Prove2me | Theorems.hex_5d.hex_91.Thm_GlobalTheory_Mean4O_IsCompModel_dense_comp
-- name    : GlobalTheory.Mean4O.IsCompModel.dense_comp
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T08:56:22.086494+00:00
-- url     : https://prove2.me/theorems/5d91cf4c-195b-5f6d-be3c-8981f515e5e4
-- title:
--   Is Comp Model: dense comp
-- statement:
--   The Is Comp Model construction uses the dense comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/EqOfSpecializesOfFinite.lean#L399-L405
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/EqOfSpecializesOfFinite.lean#L399-L405

import Mathlib
import Definitions.hex_e8.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NefFibOfIsNef
import Definitions.hex_aa.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SlopeTestRemainingChoices
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_28.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqOfSpecializesOfFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions.WeightThresholdDefs GlobalTheory.ArInt GlobalTheory.Mean4
noncomputable section
open GlobalTheory GlobalTheory.Mean4O
attribute [instance] ArMod.ring ArMod.int
variable {D : D7} {Y : ShimX D.what₂.Tau}

theorem GlobalTheory.Mean4O.IsCompModel.dense_comp {A : SlopeTestRemainingChoices Y} {c : Y.Comp} {m : ArMod (dimY Y)} {b : Y.Pt → m.X}
    (h : IsCompModel A c m b) : A.dense c (Y.compPt ⁻¹' {c}) ∧ ¬ A.dense c ∅ := by sorry
