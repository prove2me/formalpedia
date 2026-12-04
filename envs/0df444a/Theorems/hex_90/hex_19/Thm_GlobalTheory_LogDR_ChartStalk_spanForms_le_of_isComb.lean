-- Prove2me | Theorems.hex_90.hex_19.Thm_GlobalTheory_LogDR_ChartStalk_spanForms_le_of_isComb
-- name    : GlobalTheory.LogDR.ChartStalk.spanForms_le_of_isComb
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T13:43:28.170482+00:00
-- url     : https://prove2.me/theorems/9019c748-35f7-5300-816a-74c418740979
-- title:
--   Chart Stalk: span Forms le of is Comb
-- statement:
--   The Chart Stalk construction uses the span Forms le of is Comb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogFormsEqChartForms.lean#L25-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogFormsEqChartForms.lean#L25-L41

import Mathlib
import Definitions.hex_34.hex_a8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLifted
import Definitions.hex_a7.hex_c2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CechFam
import Definitions.hex_b9.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogFormsEqChartForms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace GlobalTheory GlobalTheory.DI GlobalTheory.LogDR GlobalTheory.Cartier
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LogDR GlobalTheory.LogDR.ChartStalk
variable {K : Type} [Field K]

theorem GlobalTheory.LogDR.ChartStalk.spanForms_le_of_isComb (A : Subring K) {M : Set K} {H H' : Set Ω[K⁄ℤ]} (a : ℕ)
    (hM : ∀ c ∈ M, ∀ b ∈ A, c * b ∈ M) (hH : ∀ v ∈ H, IsComb A H' v) :
    spanForms M H a ≤ spanForms M H' a := by sorry
