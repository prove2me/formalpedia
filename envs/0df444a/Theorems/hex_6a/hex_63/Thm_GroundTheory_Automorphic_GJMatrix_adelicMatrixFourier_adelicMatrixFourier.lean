-- Prove2me | Theorems.hex_6a.hex_63.Thm_GroundTheory_Automorphic_GJMatrix_adelicMatrixFourier_adelicMatrixFourier
-- name    : GroundTheory.Automorphic.GJMatrix.adelicMatrixFourier_adelicMatrixFourier
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T08:18:37.800159+00:00
-- url     : https://prove2.me/theorems/6a635e41-f3b0-5b77-a03a-59a82e7037da
-- title:
--   GJMatrix: adelic Matrix Fourier adelic Matrix Fourier
-- statement:
--   The GJMatrix construction uses the adelic Matrix Fourier adelic Matrix Fourier property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJMatrixSchwartz.lean#L137-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJMatrixSchwartz.lean#L137-L147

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

theorem GroundTheory.Automorphic.GJMatrix.adelicMatrixFourier_adelicMatrixFourier {Φ : Matrix (Fin n) (Fin n) 𝔸[K] → ℂ}
    (hΦ : Φ ∈ matrixSchwartzBruhat K n) :
    adelicMatrixFourier K (adelicMatrixFourier K Φ) = fun x ↦ Φ (-x) := by sorry
