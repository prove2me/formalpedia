-- Prove2me | Theorems.hex_8c.hex_fc.Thm_P2M_GroundTheory_Heights__Heights_SectionsLatticeFS_L2MonomialOrthogonality_continuous_monoInner_rep_7accef487f99
-- name    : P2M_GroundTheory_Heights__Heights_SectionsLatticeFS_L2MonomialOrthogonality_continuous_monoInner_rep_7accef487f99
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T02:33:53.544361+00:00
-- url     : https://prove2.me/theorems/8cfcfb44-2890-5ae2-9552-1cce02509c1a
-- title:
--   P2 M Ground Theory Heights  Heights Sections Lattice FS L2 Monomial Orthogonality continuous mono Inner rep 7accef487f99: P2 M Ground Theory Heights  Heights Sections Lattice FS L2 Monomial Orthogonal
-- statement:
--   The P2 M Ground Theory Heights  Heights Sections Lattice FS L2 Monomial Orthogonality continuous mono Inner rep 7accef487f99 construction uses the P2 M Ground Theory Heights  Heights Sections Lattice FS L2 Monomial Orthogonality continuous mono Inner rep 7accef487f99 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HomogeneousLocalization/IntegralMonoInnerEqZero.lean#L51-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HomogeneousLocalization/IntegralMonoInnerEqZero.lean#L51-L68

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

theorem P2M_GroundTheory_Heights__Heights_SectionsLatticeFS_L2MonomialOrthogonality_continuous_monoInner_rep_7accef487f99 {n : ℕ} {a b : Fin (N + 1) →₀ ℕ} (ha : a.degree = n)
    (hb : b.degree = n) : Continuous fun x : CP N => monoInner n a b x.rep := by sorry

alias «GroundTheory».«Heights₂».«Heights».«SectionsLatticeFS».«L2MonomialOrthogonality».«continuous_monoInner_rep» := P2M_GroundTheory_Heights__Heights_SectionsLatticeFS_L2MonomialOrthogonality_continuous_monoInner_rep_7accef487f99
