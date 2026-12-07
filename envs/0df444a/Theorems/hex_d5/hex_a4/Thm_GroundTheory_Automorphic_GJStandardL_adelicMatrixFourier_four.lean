-- Prove2me | Theorems.hex_d5.hex_a4.Thm_GroundTheory_Automorphic_GJStandardL_adelicMatrixFourier_four
-- name    : GroundTheory.Automorphic.GJStandardL.adelicMatrixFourier_four
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T07:58:34.439154+00:00
-- url     : https://prove2.me/theorems/d5a43370-3377-59e3-acb2-f8a5c97567a7
-- title:
--   GJStandard L: adelic Matrix Fourier four
-- statement:
--   The GJStandard L construction uses the adelic Matrix Fourier four property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJStandardL.lean#L60-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJStandardL.lean#L60-L67

import Mathlib
import Definitions.hex_c7.hex_1f.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLEngine
import Definitions.hex_16.hex_45.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLDual
import Definitions.hex_dc.hex_bc.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLFourier
import Definitions.hex_4a.hex_ee.Def_GroundTheory_AutomorphicForms_GL2_GJStandardL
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

theorem GroundTheory.Automorphic.GJStandardL.adelicMatrixFourier_four {Ψ : Matrix (Fin n) (Fin n) 𝔸[K] → ℂ}
    (hΨ : Ψ ∈ GJMatrix.matrixSchwartzBruhat K n) :
    GJMatrix.adelicMatrixFourier K (GJMatrix.adelicMatrixFourier K (GJMatrix.adelicMatrixFourier K
      (GJMatrix.adelicMatrixFourier K Ψ))) = Ψ := by sorry
