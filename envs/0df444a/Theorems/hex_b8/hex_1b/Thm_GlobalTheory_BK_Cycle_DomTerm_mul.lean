-- Prove2me | Theorems.hex_b8.hex_1b.Thm_GlobalTheory_BK_Cycle_DomTerm_mul
-- name    : GlobalTheory.BK.Cycle.DomTerm.mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:53:13.419865+00:00
-- url     : https://prove2.me/theorems/b81b2e1c-9605-4079-9d02-1212f5139a0f
-- title:
--   Dom Term: mul
-- statement:
--   The Dom Term construction uses the mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NormConstantCoeffEqOneOfEisensteinFrobeniusCycle.lean#L49-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NormConstantCoeffEqOneOfEisensteinFrobeniusCycle.lean#L49-L97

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

theorem GlobalTheory.BK.Cycle.DomTerm.mul {ρ : ℝ} (hρ : 0 < ρ) {f g : K⟦X⟧} {i j : ℕ} {c d : ℝ} (h : DomTerm ρ f i c)
    (h' : DomTerm ρ g j d) : DomTerm ρ (f * g) (i + j) (c * d) := by sorry
