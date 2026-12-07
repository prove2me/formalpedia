-- Prove2me | Theorems.hex_bb.hex_e9.Thm_P2M_GroundTheory_Heights__Heights_ChowlaSelberg_ClassMean_LFunction_one_eq_e39afc2d3fd3
-- name    : P2M_GroundTheory_Heights__Heights_ChowlaSelberg_ClassMean_LFunction_one_eq_e39afc2d3fd3
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:03:54.288202+00:00
-- url     : https://prove2.me/theorems/bbe9b98a-fa68-5426-ac21-d946becf720c
-- title:
--   P2 M Ground Theory Heights  Heights Chowla Selberg Class Mean LFunction one eq e39afc2d3fd3: P2 M Ground Theory Heights  Heights Chowla Selberg Class Mean LFunction one eq e39afc2d3fd3
-- statement:
--   The P2 M Ground Theory Heights  Heights Chowla Selberg Class Mean LFunction one eq e39afc2d3fd3 construction uses the P2 M Ground Theory Heights  Heights Chowla Selberg Class Mean LFunction one eq e39afc2d3fd3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PClassMean.lean#L126-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PClassMean.lean#L126-L139

import Mathlib
import Definitions.hex_67.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_Statements
import Definitions.hex_f3.hex_c8.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PClassMean
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.ChowlaSelberg
open NumberField GroundTheory.Global GroundTheory.Global.Elliptic Filter Topology
open scoped nonZeroDivisors Real ModularForm UpperHalfPlane
noncomputable section
open GroundTheory.Heights₂.Heights.ChowlaSelberg.ClassMean
variable {K : Type} [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]

theorem P2M_GroundTheory_Heights__Heights_ChowlaSelberg_ClassMean_LFunction_one_eq_e39afc2d3fd3 (S : PrimeDiscriminant K) :
    DirichletCharacter.LFunction (Quadratic.kronecker K) 1 =
      (((Units.torsionOrder K : ℝ)⁻¹ * (2 / Real.sqrt S.d) * classNumber K * π : ℝ) : ℂ) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ChowlaSelberg».«ClassMean».«LFunction_one_eq» := P2M_GroundTheory_Heights__Heights_ChowlaSelberg_ClassMean_LFunction_one_eq_e39afc2d3fd3
