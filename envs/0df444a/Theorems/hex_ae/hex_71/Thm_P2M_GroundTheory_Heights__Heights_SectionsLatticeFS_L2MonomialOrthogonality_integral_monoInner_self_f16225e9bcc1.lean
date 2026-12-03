-- Prove2me | Theorems.hex_ae.hex_71.Thm_P2M_GroundTheory_Heights__Heights_SectionsLatticeFS_L2MonomialOrthogonality_integral_monoInner_self_f16225e9bcc1
-- name    : P2M_GroundTheory_Heights__Heights_SectionsLatticeFS_L2MonomialOrthogonality_integral_monoInner_self_f16225e9bcc1
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T02:33:46.910421+00:00
-- url     : https://prove2.me/theorems/ae71c2d8-9017-55e7-8f20-55f6a7c769d7
-- title:
--   P2 M Ground Theory Heights  Heights Sections Lattice FS L2 Monomial Orthogonality integral mono Inner self f16225e9bcc1: P2 M Ground Theory Heights  Heights Sections Lattice FS L2 Monomial Orthogonali
-- statement:
--   The P2 M Ground Theory Heights  Heights Sections Lattice FS L2 Monomial Orthogonality integral mono Inner self f16225e9bcc1 construction uses the P2 M Ground Theory Heights  Heights Sections Lattice FS L2 Monomial Orthogonality integral mono Inner self f16225e9bcc1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HomogeneousLocalization/IntegralMonoInnerEqZero.lean#L164-L177
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HomogeneousLocalization/IntegralMonoInnerEqZero.lean#L164-L177

import Mathlib
import Definitions.hex_dc.hex_4e.Def_GroundTheory_HeightsAndTheta_Heights_HomogeneousLocalization_Statements
import Definitions.hex_a7.hex_b8.Def_GroundTheory_HeightsAndTheta_Heights_HomogeneousLocalization_IntegralMonoInnerEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace NumberField GroundTheory.Arith.SchemeCoh
  MeasureTheory MvPolynomial TensorProduct
open scoped LinearAlgebra.Projectivization
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section
open GroundTheory.Heights₂.Heights.SectionsLatticeFS
open ProjScheme
open GroundTheory.Heights₂.Heights.SectionsLatticeFS.L2MonomialOrthogonality
variable {N : ℕ}

theorem P2M_GroundTheory_Heights__Heights_SectionsLatticeFS_L2MonomialOrthogonality_integral_monoInner_self_f16225e9bcc1 (a : Fin (N + 1) →₀ ℕ) :
    ∫ x, monoInner a.degree a a x.rep ∂CP.fsMeasure N =
      (((∏ i, ((a i).factorial : ℝ)) * N.factorial / (a.degree + N).factorial : ℝ) : ℂ) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«SectionsLatticeFS».«L2MonomialOrthogonality».«integral_monoInner_self» := P2M_GroundTheory_Heights__Heights_SectionsLatticeFS_L2MonomialOrthogonality_integral_monoInner_self_f16225e9bcc1
