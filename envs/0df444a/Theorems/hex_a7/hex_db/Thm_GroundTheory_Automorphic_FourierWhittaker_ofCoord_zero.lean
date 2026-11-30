-- Prove2me | Theorems.hex_a7.hex_db.Thm_GroundTheory_Automorphic_FourierWhittaker_ofCoord_zero
-- name    : GroundTheory.Automorphic.FourierWhittaker.ofCoord_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T22:08:14.969776+00:00
-- url     : https://prove2.me/theorems/a7dbcea8-1cc1-55f1-9c1a-c83218c65c99
-- title:
--   Fourier Whittaker: of Coord zero
-- statement:
--   The Fourier Whittaker construction uses the of Coord zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/AdelicCharPairTorusPtSingle.lean#L27-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/AdelicCharPairTorusPtSingle.lean#L27-L30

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

theorem GroundTheory.Automorphic.FourierWhittaker.ofCoord_zero : ofCoord (0 : BIdx K → ℝ) = 0 := by sorry
