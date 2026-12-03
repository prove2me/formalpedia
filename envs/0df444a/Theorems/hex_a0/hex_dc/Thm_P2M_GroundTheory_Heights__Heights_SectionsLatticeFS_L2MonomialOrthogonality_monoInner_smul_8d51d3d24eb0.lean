-- Prove2me | Theorems.hex_a0.hex_dc.Thm_P2M_GroundTheory_Heights__Heights_SectionsLatticeFS_L2MonomialOrthogonality_monoInner_smul_8d51d3d24eb0
-- name    : P2M_GroundTheory_Heights__Heights_SectionsLatticeFS_L2MonomialOrthogonality_monoInner_smul_8d51d3d24eb0
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T02:33:47.64194+00:00
-- url     : https://prove2.me/theorems/a0dc9c44-e721-5a5a-81f4-6f35a4e438d4
-- title:
--   P2 M Ground Theory Heights  Heights Sections Lattice FS L2 Monomial Orthogonality mono Inner smul 8d51d3d24eb0: P2 M Ground Theory Heights  Heights Sections Lattice FS L2 Monomial Orthogonality mono I
-- statement:
--   The P2 M Ground Theory Heights  Heights Sections Lattice FS L2 Monomial Orthogonality mono Inner smul 8d51d3d24eb0 construction uses the P2 M Ground Theory Heights  Heights Sections Lattice FS L2 Monomial Orthogonality mono Inner smul 8d51d3d24eb0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HomogeneousLocalization/IntegralMonoInnerEqZero.lean#L27-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HomogeneousLocalization/IntegralMonoInnerEqZero.lean#L27-L42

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

theorem P2M_GroundTheory_Heights__Heights_SectionsLatticeFS_L2MonomialOrthogonality_monoInner_smul_8d51d3d24eb0 {n : ℕ} {a b : Fin (N + 1) →₀ ℕ} (ha : a.degree = n) (hb : b.degree = n)
    (t : ℂ) (ht : t ≠ 0) (v : Fin (N + 1) → ℂ) :
    monoInner n a b (t • v) = monoInner n a b v := by sorry

alias «GroundTheory».«Heights₂».«Heights».«SectionsLatticeFS».«L2MonomialOrthogonality».«monoInner_smul» := P2M_GroundTheory_Heights__Heights_SectionsLatticeFS_L2MonomialOrthogonality_monoInner_smul_8d51d3d24eb0
