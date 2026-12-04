-- Prove2me | Theorems.hex_a0.hex_97.Thm_CompanionTheory_D_gk_HC_upq_decC
-- name    : CompanionTheory.D.gk.HC.upq_decC
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T01:21:38.989653+00:00
-- url     : https://prove2.me/theorems/a09724e5-486a-5f7f-935e-aaeb71bd4687
-- title:
--   HC: upq dec C
-- statement:
--   The HC construction uses the upq dec C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/KFiniteAnalyticVectors/AnalyticIntertwiners/AdmissibleVectors.lean#L85-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/KFiniteAnalyticVectors/AnalyticIntertwiners/AdmissibleVectors.lean#L85-L110

import Definitions.hex_1e.hex_7a.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AnalyticIntertwiners_PCDesc
import Definitions.hex_d0.hex_c5.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AnalyticIntertwiners_AdmissibleVectors
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Topology Filter
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.gk CompanionTheory.D.gk.HC
open ReciprocityTheory.ChartRestriction.DS
open Formalism.BasicNotions.TH (GrpData URep GKMod Mat upq IsKC Eab wtSub hwSub posC)
variable {n : ℕ} {M : Type} [AddCommGroup M] [Module ℂ M]
variable {p q : ℕ}

theorem CompanionTheory.D.gk.HC.upq_decC (Z : Mat p q) : ∃ Y₁ ∈ upq p q, ∃ Y₂ ∈ upq p q, Z = Y₁ + Complex.I • Y₂ ∧
    (IsKC Z → IsKC Y₁ ∧ IsKC Y₂) := by sorry
