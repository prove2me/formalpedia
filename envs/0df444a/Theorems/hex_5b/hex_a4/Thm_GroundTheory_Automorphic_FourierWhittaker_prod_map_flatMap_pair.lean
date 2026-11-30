-- Prove2me | Theorems.hex_5b.hex_a4.Thm_GroundTheory_Automorphic_FourierWhittaker_prod_map_flatMap_pair
-- name    : GroundTheory.Automorphic.FourierWhittaker.prod_map_flatMap_pair
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T22:08:14.888595+00:00
-- url     : https://prove2.me/theorems/5ba4a9f0-3a6b-50d6-82ed-aaef87223ed7
-- title:
--   Fourier Whittaker: prod map flat Map pair
-- statement:
--   The Fourier Whittaker construction uses the prod map flat Map pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/AdelicCharPairTorusPtSingle.lean#L175-L180
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/AdelicCharPairTorusPtSingle.lean#L175-L180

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

theorem GroundTheory.Automorphic.FourierWhittaker.prod_map_flatMap_pair {M : Type*} [CommMonoid M] (l : List (ι × BIdx K))
    (g : ι × BIdx K → M) :
    ((l.flatMap fun p => [p, p]).map g).prod = (l.map fun p => g p ^ 2).prod := by sorry
