-- Prove2me | Theorems.hex_5b.hex_0b.Thm_P2M_GroundTheory_Heights__Heights_SectionsLatticeFS_PolySections_polySection_add_1c30f4062ea3
-- name    : P2M_GroundTheory_Heights__Heights_SectionsLatticeFS_PolySections_polySection_add_1c30f4062ea3
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T02:34:20.72818+00:00
-- url     : https://prove2.me/theorems/5b0b8d0a-b4a7-5281-8be1-3b139ebd3ffe
-- title:
--   P2 M Ground Theory Heights  Heights Sections Lattice FS Poly Sections poly Section add 1c30f4062ea3: P2 M Ground Theory Heights  Heights Sections Lattice FS Poly Sections poly Section add 1c30f4062ea3
-- statement:
--   The P2 M Ground Theory Heights  Heights Sections Lattice FS Poly Sections poly Section add 1c30f4062ea3 construction uses the P2 M Ground Theory Heights  Heights Sections Lattice FS Poly Sections poly Section add 1c30f4062ea3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HomogeneousLocalization/PPolySections.lean#L134-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HomogeneousLocalization/PPolySections.lean#L134-L139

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

theorem P2M_GroundTheory_Heights__Heights_SectionsLatticeFS_PolySections_polySection_add_1c30f4062ea3 {n : ℕ} {P Q : MvPolynomial (Fin (N + 1)) A} (hP : P ∈ grading A N n)
    (hQ : Q ∈ grading A N n) (hPQ : P + Q ∈ grading A N n) :
    ProjScheme.polySection hPQ = ProjScheme.polySection hP + ProjScheme.polySection hQ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«SectionsLatticeFS».«PolySections».«polySection_add» := P2M_GroundTheory_Heights__Heights_SectionsLatticeFS_PolySections_polySection_add_1c30f4062ea3
