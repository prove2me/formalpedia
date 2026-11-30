-- Prove2me | Theorems.hex_98.hex_ae.Thm_CompanionTheory_D_gk_HC_smE_mem_derivedActionSpan
-- name    : CompanionTheory.D.gk.HC.smE_mem_derivedActionSpan
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-30T16:29:42.171901+00:00
-- url     : https://prove2.me/theorems/98aedf22-948b-5d34-8ba4-6a442b1bac3e
-- title:
--   HC: sm E mem derived Action Span
-- statement:
--   The HC construction uses the sm E mem derived Action Span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/KFiniteAnalyticVectors/AnalyticIntertwiners/SubquotientNontrivial.lean#L146-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/KFiniteAnalyticVectors/AnalyticIntertwiners/SubquotientNontrivial.lean#L146-L149

import Definitions.hex_4b.hex_ce.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AnalyticIntertwiners_Clause1
import Definitions.hex_c8.hex_0c.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AdmissibleSmoothVectors_FinalAll
import Definitions.hex_d3.hex_30.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_AnalyticVectors_IteratedDerivOrbit
import Definitions.hex_1e.hex_60.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AnalyticIntertwiners_SubquotientNontrivial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.gk CompanionTheory.D.gk.HC
open ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}

theorem CompanionTheory.D.gk.HC.smE_mem_derivedActionSpan (S : Submodule ℂ H) (hS : ∀ x ∈ S, x ∈ smD ε σ) (c d : Fin n) {x : H} (hx : x ∈ S) :
    ((smE ε σ c d ⟨x, hS x hx⟩ : smD ε σ) : H) ∈ derivedActionSpan S hS := by sorry
