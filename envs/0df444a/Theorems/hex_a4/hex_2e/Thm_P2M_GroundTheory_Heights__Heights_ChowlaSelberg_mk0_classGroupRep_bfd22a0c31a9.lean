-- Prove2me | Theorems.hex_a4.hex_2e.Thm_P2M_GroundTheory_Heights__Heights_ChowlaSelberg_mk0_classGroupRep_bfd22a0c31a9
-- name    : P2M_GroundTheory_Heights__Heights_ChowlaSelberg_mk0_classGroupRep_bfd22a0c31a9
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T07:59:29.597007+00:00
-- url     : https://prove2.me/theorems/a42eafe0-d94b-550c-b3d2-035a1af5e740
-- title:
--   P2 M Ground Theory Heights  Heights Chowla Selberg mk0 class Group Rep bfd22a0c31a9: P2 M Ground Theory Heights  Heights Chowla Selberg mk0 class Group Rep bfd22a0c31a9
-- statement:
--   The P2 M Ground Theory Heights  Heights Chowla Selberg mk0 class Group Rep bfd22a0c31a9 construction uses the P2 M Ground Theory Heights  Heights Chowla Selberg mk0 class Group Rep bfd22a0c31a9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/Statements.lean#L76-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/Statements.lean#L76-L77

import Mathlib
import Definitions.hex_38.hex_ba.Def_GroundTheory_GlobalFields_ComplexMultiplication_ClassGroupAction
import Definitions.hex_4f.hex_42.Def_GroundTheory_GlobalFields_ComplexMultiplication_JInvariant
import Definitions.hex_ae.hex_5c.Def_GroundTheory_GlobalFields_ComplexMultiplication_DifferentialConstantField
import Definitions.hex_0d.hex_43.Def_GroundTheory_GlobalFields_AnalyticClassNumber_Quadratic
import Definitions.hex_67.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_Statements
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
open NumberField GroundTheory.Global GroundTheory.Global.Elliptic GroundTheory.Arith.Abelian Filter Topology
open scoped nonZeroDivisors Real ModularForm UpperHalfPlane
noncomputable section
variable {K : Type} [Field K] [NumberField K]

theorem P2M_GroundTheory_Heights__Heights_ChowlaSelberg_mk0_classGroupRep_bfd22a0c31a9 (C : ClassGroup (𝓞 K)) : ClassGroup.mk0 (classRep C) = C := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ChowlaSelberg».«mk0_classGroupRep» := P2M_GroundTheory_Heights__Heights_ChowlaSelberg_mk0_classGroupRep_bfd22a0c31a9
