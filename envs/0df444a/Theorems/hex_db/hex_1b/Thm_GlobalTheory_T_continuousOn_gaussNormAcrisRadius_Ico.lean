-- Prove2me | Theorems.hex_db.hex_1b.Thm_GlobalTheory_T_continuousOn_gaussNormAcrisRadius_Ico
-- name    : GlobalTheory.T.continuousOn_gaussNormAcrisRadius_Ico
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T09:41:46.601764+00:00
-- url     : https://prove2.me/theorems/db1b9ebe-7b57-5dd1-95a4-1507aeb1344c
-- title:
--   T: continuous On gauss Norm Acris Radius Ico
-- statement:
--   The T construction uses the continuous On gauss Norm Acris Radius Ico property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ContinuousOnGaussNormAcrisRadiusIcoStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ContinuousOnGaussNormAcrisRadiusIcoStatement.lean#L7-L8

import Mathlib
import Definitions.hex_92.hex_47.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousOnGaussNormAcrisRadiusIco
import Definitions.hex_d7.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsGauss
import Definitions.hex_5c.hex_79.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousOnGaussNormAcrisRadiusIcoStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PMon.Gauss
open scoped Formalism.Per
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.continuousOn_gaussNormAcrisRadius_Ico : ∀ (l : ℕ) [Fact l.Prime] (x : Formalism.Per.Acris l), ContinuousOn (fun ρ => gC l ρ x) (Set.Ico (l : ℝ)⁻¹ 1) := by sorry
