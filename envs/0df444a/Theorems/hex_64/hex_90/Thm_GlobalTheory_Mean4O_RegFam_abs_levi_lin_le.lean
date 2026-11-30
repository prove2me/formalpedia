-- Prove2me | Theorems.hex_64.hex_90.Thm_GlobalTheory_Mean4O_RegFam_abs_levi_lin_le
-- name    : GlobalTheory.Mean4O.RegFam.abs_levi_lin_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T09:00:03.191023+00:00
-- url     : https://prove2.me/theorems/6490dbee-4cd7-5286-8e9c-5072ab679d48
-- title:
--   Reg Fam: abs levi lin le
-- statement:
--   The Reg Fam construction uses the abs levi lin le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviAtSubConst.lean#L51-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviAtSubConst.lean#L51-L72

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
variable [CompactSpace X] [T2Space X]

theorem GlobalTheory.Mean4O.RegFam.abs_levi_lin_le {ι : Type} [Fintype ι] {N : ℕ} {Om : LocPot X} (hO : IsPotential A Om) (hp : IsPosPot A Om)
    (th : (ι → Fin N → ℝ) → LocPot X) (hth : ∀ u, IsPotential A (th u))
    (hlin : ∀ j, ∀ y ∈ (A.chart j).target, ∀ w, IsLinearMap ℝ fun u => leviAt A (th u) j y w) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u j, ∀ y ∈ (A.chart j).target, ∀ w,
      |leviAt A (th u) j y w| ≤ C * ‖u‖ * leviAt A Om j y w := by sorry
