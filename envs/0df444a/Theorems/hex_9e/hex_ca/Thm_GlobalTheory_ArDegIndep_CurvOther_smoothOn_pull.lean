-- Prove2me | Theorems.hex_9e.hex_ca.Thm_GlobalTheory_ArDegIndep_CurvOther_smoothOn_pull
-- name    : GlobalTheory.ArDegIndep.CurvOther.smoothOn_pull
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T01:19:35.492392+00:00
-- url     : https://prove2.me/theorems/9eca1f69-3a77-5be5-9221-5b30949a4f57
-- title:
--   Curv Other: smooth On pull
-- statement:
--   The Curv Other construction uses the smooth On pull property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PoincarePotentialPshLimit.lean#L158-L170
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PoincarePotentialPshLimit.lean#L158-L170

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_e4.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChgEqChgWith
import Definitions.hex_ce.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TruncatedPlurisubharmonicCorrectionStatement
import Definitions.hex_d0.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TruncatedPotentialSmooth
import Definitions.hex_62.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjInvGradedReferenceLines
import Definitions.hex_5f.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSetupCore
import Definitions.hex_33.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SncComponentsLocalSnc
import Definitions.hex_a2.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HalfMetWeightEqPotentialHolo
import Definitions.hex_f8.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviAtLinearCombinationPotential
import Definitions.hex_d3.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PoincarePotentialPshLimit
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal Classical
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions.DV Formalism.MainNotions.WeightThresholdDefs GlobalTheory.FlagPoly GlobalTheory.FlagAr Filter Topology
open GlobalTheory.ArDegIndep
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ArDegIndep GlobalTheory.ArDegIndep.CurvOther
open CategoryTheory AlgebraicGeometry TopologicalSpace
open GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.Mean4O.CombForm
open scoped ContDiff
variable {e e' : ℕ} {X X' : Type} [TopologicalSpace X] [TopologicalSpace X'] {A : FinHolAtlas e X}
  {A' : FinHolAtlas e' X'}

theorem GlobalTheory.ArDegIndep.CurvOther.smoothOn_pull {g : X → X'} (hg : HoloMap A A' g) {U : Set X'} (hU : IsOpen U) {f : X' → ℝ}
    (hf : A'.SmoothOn U f) : A.SmoothOn (g ⁻¹' U) (f ∘ g) := by sorry
