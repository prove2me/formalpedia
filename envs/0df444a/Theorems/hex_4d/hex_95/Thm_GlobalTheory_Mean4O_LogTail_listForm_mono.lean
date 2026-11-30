-- Prove2me | Theorems.hex_4d.hex_95.Thm_GlobalTheory_Mean4O_LogTail_listForm_mono
-- name    : GlobalTheory.Mean4O.LogTail.listForm_mono
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T13:07:09.059454+00:00
-- url     : https://prove2.me/theorems/4d9547bc-9ef3-56d6-af63-ed2e7d5e0444
-- title:
--   Log Tail: list Form mono
-- statement:
--   The Log Tail construction uses the list Form mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MixedIntegralTailBoundExists.lean#L185-L206
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MixedIntegralTailBoundExists.lean#L185-L206

import Mathlib
import Definitions.hex_7f.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FirstChernLeviEqConstant
import Definitions.hex_6b.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedIntegralCutoffLogDecayStatement
import Definitions.hex_cf.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TailLogIntegralBoundOfDistributionStatement
import Definitions.hex_4d.hex_c2.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_DegreeIntA
import Definitions.hex_5b.hex_07.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_MaMeasureB
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_ca.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedIntegralTailBoundExists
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
open MeasureTheory
noncomputable section
open GlobalTheory GlobalTheory.Mean4O GlobalTheory.Mean4O.LogTail
variable {e : ℕ} {X : Type} [TopologicalSpace X]

theorem GlobalTheory.Mean4O.LogTail.listForm_mono {A : FinHolAtlas e X} {Z : Set X} {r : X → ℝ} {Om : LocPot X} (hb : IsBd A Z r Om)
    {K K' : ℝ} (hK : K ≤ K') {T : LocPot X} (h : ListForm A Z r Om K T) : ListForm A Z r Om K' T := by sorry
