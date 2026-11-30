-- Prove2me | Theorems.hex_7d.hex_f4.Thm_GroundTheory_Automorphic_FourierWhittaker_supSum_zero
-- name    : GroundTheory.Automorphic.FourierWhittaker.supSum_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T23:06:17.21119+00:00
-- url     : https://prove2.me/theorems/7df457e3-47d2-5d7a-896e-1a87fe6601a3
-- title:
--   Fourier Whittaker: sup Sum zero
-- statement:
--   The Fourier Whittaker construction uses the sup Sum zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/Single.lean#L81-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/Single.lean#L81-L81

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

theorem GroundTheory.Automorphic.FourierWhittaker.supSum_zero (m : ℕ) : supSum m (0 : Pos n → 𝔸[K]) = 0 := by sorry
