-- Prove2me | Theorems.hex_c0.hex_24.Thm_GlobalTheory_Mean4O_InterpFam_one_le_log
-- name    : GlobalTheory.Mean4O.InterpFam.one_le_log
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T08:40:50.303131+00:00
-- url     : https://prove2.me/theorems/c024e79d-64af-50f2-82f5-29a53a8d637c
-- title:
--   Interp Fam: one le log
-- statement:
--   The Interp Fam construction uses the one le log property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwiceDifferentiableOfPotential.lean#L141-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwiceDifferentiableOfPotential.lean#L141-L143

import Mathlib
import Definitions.hex_7f.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FirstChernLeviEqConstant
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_1c.hex_8d.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailBoundA
import Definitions.hex_a2.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwiceDifferentiableOfPotential
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.WeightThresholdDefs Filter Topology Classical
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.FlagPoly GlobalTheory.FlagAr GlobalTheory.Mean4 GlobalTheory.Mean4O
noncomputable section
open GlobalTheory GlobalTheory.Mean4O GlobalTheory.Mean4O.InterpFam
variable {e : ℕ} {X : Type} [TopologicalSpace X] {A : FinHolAtlas e X}

theorem GlobalTheory.Mean4O.InterpFam.one_le_log {Z : Set X} {r : X → ℝ} (hr : ∀ x, x ∉ Z → Real.exp 1 ≤ r x) {x : X} (hx : x ∉ Z) :
    1 ≤ Real.log (r x) := by sorry
