-- Prove2me | Theorems.hex_89.hex_94.Thm_GlobalTheory_RamValCheck_one_le_vLa
-- name    : GlobalTheory.RamValCheck.one_le_vLa
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T07:59:20.026849+00:00
-- url     : https://prove2.me/theorems/8994ba8d-5b47-5cae-b9b1-25e9a7258fb8
-- title:
--   Ram Val Check: one le v La
-- statement:
--   The Ram Val Check construction uses the one le v La property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/JetSurvey/SumExtendByZeroLeSum.lean#L18-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/JetSurvey/SumExtendByZeroLeSum.lean#L18-L28

import Mathlib
import Definitions.hex_64.hex_7f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_PlaceBoundOddRamifiedOfCharts
import Definitions.hex_fe.hex_be.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_SumExtendByZeroLeSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RamValCheck
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.PullbackSections

theorem GlobalTheory.RamValCheck.one_le_vLa {K : Type} [Field K] [NumberField K] (la : HeightOneSpectrum (𝓞 K)) (p : ℕ) (hp : p ≠ 0)
    (hla : (p : 𝓞 K) ∈ la.asIdeal) : 1 ≤ vLa la (p : K) := by sorry
