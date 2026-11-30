-- Prove2me | Theorems.hex_b0.hex_71.Thm_CompanionTheory_D_gk_HC_derivedActionSpan_isKStableOn
-- name    : CompanionTheory.D.gk.HC.derivedActionSpan_isKStableOn
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-30T16:29:29.912885+00:00
-- url     : https://prove2.me/theorems/b071122f-ad46-5034-a1e0-ba9e809a09cd
-- title:
--   HC: derived Action Span is KStable On
-- statement:
--   The HC construction uses the derived Action Span is KStable On property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/KFiniteAnalyticVectors/AnalyticIntertwiners/SubquotientNontrivial.lean#L201-L231
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/KFiniteAnalyticVectors/AnalyticIntertwiners/SubquotientNontrivial.lean#L201-L231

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

theorem CompanionTheory.D.gk.HC.derivedActionSpan_isKStableOn (hσ : Formalism.MainNotions.S.IsURepOn (Formalism.MainNotions.S.UJset ε) σ) (S : Submodule ℂ H)
    (hS : ∀ x ∈ S, x ∈ smD ε σ) (hK : Formalism.MainNotions.S.IsKStableOn ε σ S) :
    Formalism.MainNotions.S.IsKStableOn ε σ (derivedActionSpan S hS) := by sorry
