-- Prove2me | Theorems.hex_d6.hex_41.Thm_GlobalTheory_PMon_Gauss_vrlaw_rad
-- name    : GlobalTheory.PMon.Gauss.vrlaw_rad
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T06:19:54.955481+00:00
-- url     : https://prove2.me/theorems/d641a1f1-74b1-55ec-a08a-09d764d1242d
-- title:
--   Gauss: vrlaw rad
-- statement:
--   The Gauss construction uses the vrlaw rad property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AcrisValuationRadiusLaws.lean#L19-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AcrisValuationRadiusLaws.lean#L19-L25

import Mathlib
import Definitions.hex_d7.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsGauss
import Definitions.hex_6e.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsGaussGCTarget
import Definitions.hex_91.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ISupMonomialHolderLogConvexStatement
import Definitions.hex_a0.hex_69.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CocyclePartialSumIterateSuccStatement
import Definitions.hex_5e.hex_16.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaussNormAcrisRadiusPosDefiniteStatement
import Definitions.hex_05.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AcrisValuationRadiusLaws
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Formalism.Per
open GlobalTheory GlobalTheory.PMon GlobalTheory.PMon.Gauss
variable (l : ℕ) [Fact l.Prime]

theorem GlobalTheory.PMon.Gauss.vrlaw_rad (r : ℝ) (h0 : 0 < r) (h1 : r ≤ 1) :
    (l : ℝ)⁻¹ ≤ (l : ℝ) ^ (-r) ∧ (l : ℝ) ^ (-r) < 1 := by sorry
