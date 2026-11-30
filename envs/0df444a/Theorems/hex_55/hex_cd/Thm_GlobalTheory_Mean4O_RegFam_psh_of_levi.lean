-- Prove2me | Theorems.hex_55.hex_cd.Thm_GlobalTheory_Mean4O_RegFam_psh_of_levi
-- name    : GlobalTheory.Mean4O.RegFam.psh_of_levi
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T08:57:32.107006+00:00
-- url     : https://prove2.me/theorems/55cdd733-0a18-50e9-82b3-edfb62b41f97
-- title:
--   Reg Fam: psh of levi
-- statement:
--   The Reg Fam construction uses the psh of levi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviAtSubConst.lean#L24-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviAtSubConst.lean#L24-L28

import Mathlib
import Definitions.hex_1c.hex_8d.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailBoundA
import Definitions.hex_7f.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FirstChernLeviEqConstant
import Definitions.hex_89.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PotentialChartContDiffAtTwo
import Definitions.hex_41.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulLogInvSqDivLeSmall
import Definitions.hex_2b.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExpAndLogPowerLeLinear
import Definitions.hex_a6.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviAtSubConst
import Theorems.hex_5a.hex_f1.Thm_GlobalTheory_Mean4O_Deg_leviAt_add
import Theorems.hex_62.hex_15.Thm_GlobalTheory_Mean4O_Deg_leviAt_const
import Theorems.hex_5d.hex_43.Thm_GlobalTheory_Mean4O_Deg_leviAt_rsmul
import Theorems.hex_40.hex_b0.Thm_GlobalTheory_Mean4O_Deg_smooth_const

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
open GlobalTheory GlobalTheory.Mean4O GlobalTheory.Mean4O.RegFam
open GlobalTheory.Mean4O.Deg (leviAt_add leviAt_rsmul leviAt_const smooth_const)
variable {e : ℕ} {X : Type} [TopologicalSpace X] {A : FinHolAtlas e X}

theorem GlobalTheory.Mean4O.RegFam.psh_of_levi {P : LocPot X} (hP : IsPotential A P)
    (h : ∀ j, ∀ y ∈ (A.chart j).target, ∀ w, 0 ≤ leviAt A P j y w) : IsPsh A P := by sorry
