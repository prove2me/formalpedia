-- Prove2me | Theorems.hex_56.hex_d7.Thm_GroundTheory_Automorphic_GJStandardL_lintegral_eq_mul
-- name    : GroundTheory.Automorphic.GJStandardL.lintegral_eq_mul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T23:14:53.514616+00:00
-- url     : https://prove2.me/theorems/56d7dd83-5a99-573d-8a23-e696f7c99193
-- title:
--   GJStandard L: lintegral eq mul
-- statement:
--   The GJStandard L construction uses the lintegral eq mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJStandardLEuler.lean#L157-L172
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJStandardLEuler.lean#L157-L172

import Mathlib
import Definitions.hex_dc.hex_c7.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLDefs
import Definitions.hex_b6.hex_82.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLTensor
import Definitions.hex_38.hex_b6.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLBump
import Definitions.hex_fd.hex_a4.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLEuler
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Set Topology IsDedekindDomain NumberField NumberField.mixedEmbedding
open scoped NumberField.AdeleRing RestrictedProduct SchwartzMap Classical ENNReal NNReal
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GJStandardL
open GodementJacquet GLnLocal
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

theorem GroundTheory.Automorphic.GJStandardL.lintegral_eq_mul (ν : Measure (AdelicGLn.AdelicGL K n)) [ν.IsHaarMeasure]
    (μi : Measure (AdelicGLn.InfiniteAdelicGL K n)) [μi.IsHaarMeasure]
    {A : AdelicGLn.InfiniteAdelicGL K n → ℂ} {B : AdelicGLn.FiniteAdelicGL K n → ℂ}
    (hA : Measurable A) (hB : Measurable B) :
    ∫⁻ g, ‖A (archComp K n g) * B (finComp K n g)‖ₑ ∂ν =
      prodConst ν μi * ((∫⁻ x, ‖A x‖ₑ ∂μi) * ∫⁻ y, ‖B y‖ₑ ∂Measure.haar) := by sorry
