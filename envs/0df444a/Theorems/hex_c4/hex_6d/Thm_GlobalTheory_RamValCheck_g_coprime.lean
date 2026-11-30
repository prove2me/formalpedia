-- Prove2me | Theorems.hex_c4.hex_6d.Thm_GlobalTheory_RamValCheck_g_coprime
-- name    : GlobalTheory.RamValCheck.g_coprime
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T07:59:19.883732+00:00
-- url     : https://prove2.me/theorems/c46d183d-63ec-5bae-a6ad-6386529e57cf
-- title:
--   Ram Val Check: g coprime
-- statement:
--   The Ram Val Check construction uses the g coprime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/JetSurvey/SumExtendByZeroLeSum.lean#L10-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/JetSurvey/SumExtendByZeroLeSum.lean#L10-L16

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

theorem GlobalTheory.RamValCheck.g_coprime (D : D7) (k : Fin 2) (p : ℕ) (hp : p ∈ D.host.condN.primeFactors) :
    Nat.Coprime (D.host.g k) p := by sorry
