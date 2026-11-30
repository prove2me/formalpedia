-- Prove2me | Theorems.hex_7e.hex_9b.Thm_GlobalTheory_BK_Cycle_DomTerm_unique
-- name    : GlobalTheory.BK.Cycle.DomTerm.unique
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:53:39.3498+00:00
-- url     : https://prove2.me/theorems/7e9b1bbe-cee6-4e5c-a75a-71c1c2e7897c
-- title:
--   Dom Term: unique
-- statement:
--   The Dom Term construction uses the unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NormConstantCoeffEqOneOfEisensteinFrobeniusCycle.lean#L15-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NormConstantCoeffEqOneOfEisensteinFrobeniusCycle.lean#L15-L28

import Mathlib
import Definitions.hex_32.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NormPowLeNormFactorial
import Definitions.hex_6b.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormConstantCoeffEqOneOfEisensteinFrobeniusCycle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.BK GlobalTheory.BK.Cycle
open PowerSeries GlobalTheory.BK
variable {K : Type} [NormedField K] [IsUltrametricDist K]
omit [IsUltrametricDist K]

theorem GlobalTheory.BK.Cycle.DomTerm.unique {ρ : ℝ} {f : K⟦X⟧} {i j : ℕ} {c d : ℝ} (h : DomTerm ρ f i c)
    (h' : DomTerm ρ f j d) : i = j ∧ c = d := by sorry
