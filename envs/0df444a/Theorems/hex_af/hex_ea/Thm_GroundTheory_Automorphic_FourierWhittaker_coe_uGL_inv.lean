-- Prove2me | Theorems.hex_af.hex_ea.Thm_GroundTheory_Automorphic_FourierWhittaker_coe_uGL_inv
-- name    : GroundTheory.Automorphic.FourierWhittaker.coe_uGL_inv
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T23:06:19.028216+00:00
-- url     : https://prove2.me/theorems/afeafd50-6e66-5676-a536-ab7625bc5dbc
-- title:
--   Fourier Whittaker: coe u GL inv
-- statement:
--   The Fourier Whittaker construction uses the coe u GL inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/Single.lean#L169-L171
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/Single.lean#L169-L171

import Mathlib
import Definitions.hex_f3.hex_0c.Def_GroundTheory_AutomorphicForms_FourierWhittaker_PartialCoeffBlockGLEqOfVecMulEq
import Definitions.hex_a8.hex_ff.Def_GroundTheory_AutomorphicForms_FourierWhittaker_Single
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField NumberField.mixedEmbedding MeasureTheory Topology Set Filter IsDedekindDomain Matrix
open scoped NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.FourierWhittaker
open AutomorphicForm
variable {K : Type*} [Field K] [NumberField K]
variable {n : ℕ}

theorem GroundTheory.Automorphic.FourierWhittaker.coe_uGL_inv (X : Pos n → 𝔸[K]) :
    (((uGL X)⁻¹ : GL (Fin n) 𝔸[K]) : Matrix (Fin n) (Fin n) 𝔸[K]) = (uMat X).adjugate := by sorry
