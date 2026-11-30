-- Prove2me | Theorems.hex_4e.hex_0a.Thm_GroundTheory_Automorphic_FourierWhittaker_supSum_extU
-- name    : GroundTheory.Automorphic.FourierWhittaker.supSum_extU
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T23:06:18.170277+00:00
-- url     : https://prove2.me/theorems/4e0a72fa-b233-544b-90e1-a8e692aa7c4f
-- title:
--   Fourier Whittaker: sup Sum ext U
-- statement:
--   The Fourier Whittaker construction uses the sup Sum ext U property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/Single.lean#L296-L300
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/Single.lean#L296-L300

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

theorem GroundTheory.Automorphic.FourierWhittaker.supSum_extU (k : ℕ) (A : AutomorphicForm.UPos n k → 𝔸[K]) :
    supSum (k + 1) (extU A) = 0 := by sorry
