-- Prove2me | Theorems.hex_95.hex_f9.Thm_GlobalTheory_PMon_Gauss_vr_concaveOn_Ioc
-- name    : GlobalTheory.PMon.Gauss.vr_concaveOn_Ioc
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T06:20:22.321913+00:00
-- url     : https://prove2.me/theorems/95f945d0-0a29-5e06-b9e4-2d6420924bd6
-- title:
--   Gauss: vr concave On Ioc
-- statement:
--   The Gauss construction uses the vr concave On Ioc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AcrisValuationAtRadiusConcaveContSlope.lean#L53-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AcrisValuationAtRadiusConcaveContSlope.lean#L53-L66

import Mathlib
import Definitions.hex_d7.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsGauss
import Definitions.hex_5c.hex_79.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousOnGaussNormAcrisRadiusIcoStatement
import Definitions.hex_7b.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MonomialLtOfBoundedIntervalEndsStatement
import Definitions.hex_5e.hex_16.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaussNormAcrisRadiusPosDefiniteStatement
import Definitions.hex_45.hex_39.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaussNormAcrisLocallyMonomialStatement
import Definitions.hex_a4.hex_06.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AcrisValuationAtRadiusConcaveContSlope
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
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.PMon.Gauss.vr_concaveOn_Ioc {x : Formalism.Per.Acris l} (hx : x ≠ 0) :
    ConcaveOn ℝ (Set.Ioc 0 1) (fun r => vr l r x) := by sorry
