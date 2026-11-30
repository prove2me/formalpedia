-- Prove2me | Theorems.hex_c5.hex_eb.Thm_GlobalTheory_LogSupMultiple_log_supN_bounds
-- name    : GlobalTheory.LogSupMultiple.log_supN_bounds
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T15:18:30.961408+00:00
-- url     : https://prove2.me/theorems/c5eb4868-21af-5cec-87c4-4b438e362d53
-- title:
--   Log Sup Multiple: log sup N bounds
-- statement:
--   The Log Sup Multiple construction uses the log sup N bounds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/LeExpOfLogLe.lean#L29-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/LeExpOfLogLe.lean#L29-L73

import Mathlib
import Definitions.hex_eb.hex_84.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_SWEqSOf
import Definitions.hex_ae.hex_6f.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_GamAt
import Definitions.hex_0a.hex_f6.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_AdmissibleModuleIffLatticeQuotients
import Definitions.hex_17.hex_ec.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_TheoremZeroOfReducedInputs
import Definitions.hex_43.hex_ed.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_SupBoundPageRows
import Definitions.hex_e4.hex_1f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_LatOfLamSt
import Definitions.hex_b2.hex_63.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_LeExpOfLogLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.DIV.Cons Formalism.MainNotions.Gaps Formalism.L2.Pj GlobalTheory.RunIn
open GlobalTheory GlobalTheory.LogSupMultiple

theorem GlobalTheory.LogSupMultiple.log_supN_bounds : ∀ (D : D7) (B : WeightFamilies.Prov D) (j : ℕ) (w : WeightFamilies.Wt D j), (∀ (σ : B.KO →+* ℂ) (s : B.KO) (F : B.Cusp j w) (a b : ℝ), 0 ≤ a + b → Real.log ‖σ s‖ ≤ a → Real.log (B.supN j w σ F) ≤ b → 0 ≤ b → 0 ≤ a → Real.log (B.supN j w σ (s • F)) ≤ a + b) ∧ (∀ (σ : B.KO →+* ℂ) (N : ℕ) (c : Fin N → ℕ) (F : Fin N → B.Cusp j w) (b : ℝ), 0 ≤ b → (∀ i, c i ≤ N) → (∀ i, Real.log (B.supN j w σ (F i)) ≤ b) → Real.log (B.supN j w σ (∑ i, (c i : B.KO) • F i)) ≤ 2 * Real.log N + b) ∧ ∀ b : ℝ, (∑ _σ : B.KO →+* ℂ, b) / (Fintype.card (B.KO →+* ℂ) : ℝ) = b := by sorry
