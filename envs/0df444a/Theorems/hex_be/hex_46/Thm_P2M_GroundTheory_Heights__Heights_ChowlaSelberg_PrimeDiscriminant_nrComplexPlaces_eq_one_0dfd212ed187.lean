-- Prove2me | Theorems.hex_be.hex_46.Thm_P2M_GroundTheory_Heights__Heights_ChowlaSelberg_PrimeDiscriminant_nrComplexPlaces_eq_one_0dfd212ed187
-- name    : P2M_GroundTheory_Heights__Heights_ChowlaSelberg_PrimeDiscriminant_nrComplexPlaces_eq_one_0dfd212ed187
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:03:21.27405+00:00
-- url     : https://prove2.me/theorems/be462de7-fc6d-503c-b8c2-6e08110ed3db
-- title:
--   P2 M Ground Theory Heights  Heights Chowla Selberg Prime Discriminant nr Complex Places eq one 0dfd212ed187: P2 M Ground Theory Heights  Heights Chowla Selberg Prime Discriminant nr Complex Places eq
-- statement:
--   The P2 M Ground Theory Heights  Heights Chowla Selberg Prime Discriminant nr Complex Places eq one 0dfd212ed187 construction uses the P2 M Ground Theory Heights  Heights Chowla Selberg Prime Discriminant nr Complex Places eq one 0dfd212ed187 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PeriodLatticeIdeal.lean#L15-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PeriodLatticeIdeal.lean#L15-L26

import Mathlib
import Definitions.hex_67.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_Statements
import Definitions.hex_38.hex_91.Def_GroundTheory_GlobalFields_ComplexMultiplication_AlgebraicityHom
import Definitions.hex_df.hex_b0.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PeriodLatticeIdeal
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
open NumberField Module GroundTheory.Global GroundTheory.Global.Elliptic GroundTheory.Arith.Abelian WeierstrassCurve
open scoped nonZeroDivisors
noncomputable section
variable {K : Type} [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]

theorem P2M_GroundTheory_Heights__Heights_ChowlaSelberg_PrimeDiscriminant_nrComplexPlaces_eq_one_0dfd212ed187 (S : PrimeDiscriminant K) :
    InfinitePlace.nrComplexPlaces K = 1 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ChowlaSelberg».«PrimeDiscriminant».«nrComplexPlaces_eq_one» := P2M_GroundTheory_Heights__Heights_ChowlaSelberg_PrimeDiscriminant_nrComplexPlaces_eq_one_0dfd212ed187
