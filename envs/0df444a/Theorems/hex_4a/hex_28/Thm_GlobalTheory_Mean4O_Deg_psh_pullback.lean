-- Prove2me | Theorems.hex_4a.hex_28.Thm_GlobalTheory_Mean4O_Deg_psh_pullback
-- name    : GlobalTheory.Mean4O.Deg.psh_pullback
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T00:44:43.183267+00:00
-- url     : https://prove2.me/theorems/4a28644f-ba1b-5d21-8738-8dd1707125c8
-- title:
--   Deg: psh pullback
-- statement:
--   The Deg construction uses the psh pullback property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PotentialChartContDiffAtTwo.lean#L46-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PotentialChartContDiffAtTwo.lean#L46-L68

import Mathlib
import Definitions.hex_ad.hex_55.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ProjectiveLineFubiniStudyFacts
import Definitions.hex_7f.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FirstChernLeviEqConstant
import Definitions.hex_c7.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MIntEqOfLeviEq
import Definitions.hex_89.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PotentialChartContDiffAtTwo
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
open GlobalTheory GlobalTheory.Mean4O GlobalTheory.Mean4O.Deg
variable {e : ℕ} {X : Type} [TopologicalSpace X]

theorem GlobalTheory.Mean4O.Deg.psh_pullback {e' : ℕ} {Y : Type} [TopologicalSpace Y] (A : FinHolAtlas e X) (B : FinHolAtlas e' Y) (h : Y → X)
    (hh : HoloMap B A h) {P : LocPot X} (hP : IsPotential A P) (hp : IsPsh A P) : IsPsh B (P.pullback h hh.1) := by sorry
