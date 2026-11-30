-- Prove2me | Theorems.hex_9b.hex_4d.Thm_GlobalTheory_Mean4O_InterpFam_lv_fun
-- name    : GlobalTheory.Mean4O.InterpFam.lv_fun
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T08:41:37.369816+00:00
-- url     : https://prove2.me/theorems/9b4d8b2a-49eb-5e7f-906c-671e61b7da07
-- title:
--   Interp Fam: lv fun
-- statement:
--   The Interp Fam construction uses the lv fun property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwiceDifferentiableOfPotential.lean#L51-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwiceDifferentiableOfPotential.lean#L51-L55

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

theorem GlobalTheory.Mean4O.InterpFam.lv_fun {u p : X → ℝ} {j : Fin A.n} {y : Fin e → ℂ} (hu : TwiceDifferentiableInChart A (LocPot.ofFun u) j y)
    (hp : TwiceDifferentiableInChart A (LocPot.ofFun p) j y) (c : ℝ) (w : Fin e → ℂ) :
    leviAt A (LocPot.ofFun fun x => u x + c * p x) j y w =
      leviAt A (LocPot.ofFun u) j y w + c * leviAt A (LocPot.ofFun p) j y w := by sorry
