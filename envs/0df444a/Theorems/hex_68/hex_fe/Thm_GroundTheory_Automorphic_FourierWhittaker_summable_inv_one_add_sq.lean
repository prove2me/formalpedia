-- Prove2me | Theorems.hex_68.hex_fe.Thm_GroundTheory_Automorphic_FourierWhittaker_summable_inv_one_add_sq
-- name    : GroundTheory.Automorphic.FourierWhittaker.summable_inv_one_add_sq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T22:10:15.474691+00:00
-- url     : https://prove2.me/theorems/68fe2885-9da3-4a93-b023-f40e914cdce8
-- title:
--   Fourier Whittaker: summable inv one add sq
-- statement:
--   The Fourier Whittaker construction uses the summable inv one add sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/AdelicCharPairTorusPtSingle.lean#L151-L161
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/AdelicCharPairTorusPtSingle.lean#L151-L161

import Mathlib
import Definitions.hex_aa.hex_ff.Def_GroundTheory_AutomorphicForms_FourierWhittaker_AlgebraMapIntegerMemIntegralFiniteAdeles
import Definitions.hex_da.hex_0b.Def_GroundTheory_AutomorphicForms_FourierWhittaker_AdelicCharPairTorusPtSingle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField NumberField.mixedEmbedding MeasureTheory Topology Set Filter IsDedekindDomain
  Module
open scoped NumberField.AdeleRing FourierTransform Real
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.FourierWhittaker
set_option linter.unusedSectionVars false
variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι]

theorem GroundTheory.Automorphic.FourierWhittaker.summable_inv_one_add_sq : Summable fun n : ℤ => 1 / (1 + (n : ℝ) ^ 2) := by sorry
