-- Prove2me | Theorems.hex_6c.hex_40.Thm_P2M_GroundTheory_Heights__Heights_SectionsLatticeFS_PolySections_degree_eq_of_weight_622d2e373bfe
-- name    : P2M_GroundTheory_Heights__Heights_SectionsLatticeFS_PolySections_degree_eq_of_weight_622d2e373bfe
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T02:34:20.703485+00:00
-- url     : https://prove2.me/theorems/6c40e010-9141-5ae7-88e9-7e534e9fc4a1
-- title:
--   P2 M Ground Theory Heights  Heights Sections Lattice FS Poly Sections degree eq of weight 622d2e373bfe: P2 M Ground Theory Heights  Heights Sections Lattice FS Poly Sections degree eq of weight 622d2e
-- statement:
--   The P2 M Ground Theory Heights  Heights Sections Lattice FS Poly Sections degree eq of weight 622d2e373bfe construction uses the P2 M Ground Theory Heights  Heights Sections Lattice FS Poly Sections degree eq of weight 622d2e373bfe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HomogeneousLocalization/PPolySections.lean#L20-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HomogeneousLocalization/PPolySections.lean#L20-L23

import Mathlib
import Definitions.hex_dc.hex_4e.Def_GroundTheory_HeightsAndTheta_Heights_HomogeneousLocalization_Statements
import Definitions.hex_65.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_HomogeneousLocalization_PPolySections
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
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace GroundTheory.Arith.SchemeCoh
  GroundTheory.Arith.SchemeCoh.ProjSpace MvPolynomial
universe u
attribute [local instance] MvPolynomial.gradedAlgebra algebraOfOver
noncomputable section
open GroundTheory.Heights₂.Heights.SectionsLatticeFS GroundTheory.Heights₂.Heights.SectionsLatticeFS.PolySections
variable {A : Type u} [CommRing A] {N : ℕ}

theorem P2M_GroundTheory_Heights__Heights_SectionsLatticeFS_PolySections_degree_eq_of_weight_622d2e373bfe {e : Fin (N + 1) →₀ ℕ} {n : ℕ} (h : Finsupp.weight 1 e = n) :
    e.degree = n := by sorry

alias «GroundTheory».«Heights₂».«Heights».«SectionsLatticeFS».«PolySections».«degree_eq_of_weight» := P2M_GroundTheory_Heights__Heights_SectionsLatticeFS_PolySections_degree_eq_of_weight_622d2e373bfe
