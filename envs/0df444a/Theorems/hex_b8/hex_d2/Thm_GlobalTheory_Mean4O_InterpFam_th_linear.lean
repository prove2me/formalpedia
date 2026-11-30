-- Prove2me | Theorems.hex_b8.hex_d2.Thm_GlobalTheory_Mean4O_InterpFam_th_linear
-- name    : GlobalTheory.Mean4O.InterpFam.th_linear
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T08:41:39.930306+00:00
-- url     : https://prove2.me/theorems/b8d2c2d5-fa74-52ce-875c-58bd4bf6057f
-- title:
--   Interp Fam: th linear
-- statement:
--   The Interp Fam construction uses the th linear property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwiceDifferentiableOfPotential.lean#L244-L252
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwiceDifferentiableOfPotential.lean#L244-L252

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

theorem GlobalTheory.Mean4O.InterpFam.th_linear {D : D7} {Y : ShimX D.what₂.Tau} (T : Real0 Y) (c : Y.Comp) (σ : Fin ((T.M c).n + 1))
    (j : Fin ((T.M c).A σ).n) (y : Fin (dimY Y) → ℂ) (hy : y ∈ (((T.M c).A σ).chart j).target)
    (w : Fin (dimY Y) → ℂ) : IsLinearMap ℝ fun u => leviAt ((T.M c).A σ) ((T.F c).th u σ) j y w := by sorry
