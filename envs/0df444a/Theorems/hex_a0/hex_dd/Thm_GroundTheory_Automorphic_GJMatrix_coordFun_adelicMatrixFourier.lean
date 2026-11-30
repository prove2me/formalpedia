-- Prove2me | Theorems.hex_a0.hex_dd.Thm_GroundTheory_Automorphic_GJMatrix_coordFun_adelicMatrixFourier
-- name    : GroundTheory.Automorphic.GJMatrix.coordFun_adelicMatrixFourier
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T08:18:35.589532+00:00
-- url     : https://prove2.me/theorems/a0dd0722-5914-5746-acd5-aebdd4ddba88
-- title:
--   GJMatrix: coord Fun adelic Matrix Fourier
-- statement:
--   The GJMatrix construction uses the coord Fun adelic Matrix Fourier property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJMatrixSchwartz.lean#L122-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJMatrixSchwartz.lean#L122-L127

import Mathlib
import Definitions.hex_f8.hex_71.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixAdelic
import Definitions.hex_bd.hex_4c.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixCoord
import Definitions.hex_17.hex_fd.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixLocal
import Definitions.hex_d3.hex_53.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixSchwartz
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.GJMatrix
open GroundTheory.Global NumberField NumberField.mixedEmbedding MeasureTheory Matrix
open scoped NumberField.AdeleRing
noncomputable section
variable (K : Type*) [Field K] [NumberField K] (n : ℕ)
variable {K n}

theorem GroundTheory.Automorphic.GJMatrix.coordFun_adelicMatrixFourier (Φ : Matrix (Fin n) (Fin n) 𝔸[K] → ℂ) :
    coordFun (adelicMatrixFourier K Φ) =
      fun z ↦ adelicFourierPi K (coordFun Φ) (fun p ↦ z p.swap) := by sorry
