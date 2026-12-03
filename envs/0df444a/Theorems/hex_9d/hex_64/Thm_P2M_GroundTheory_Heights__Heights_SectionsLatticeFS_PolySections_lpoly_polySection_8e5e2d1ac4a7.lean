-- Prove2me | Theorems.hex_9d.hex_64.Thm_P2M_GroundTheory_Heights__Heights_SectionsLatticeFS_PolySections_lpoly_polySection_8e5e2d1ac4a7
-- name    : P2M_GroundTheory_Heights__Heights_SectionsLatticeFS_PolySections_lpoly_polySection_8e5e2d1ac4a7
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T02:34:19.87556+00:00
-- url     : https://prove2.me/theorems/9d649e55-bf8d-5904-829f-e8972e91897d
-- title:
--   P2 M Ground Theory Heights  Heights Sections Lattice FS Poly Sections lpoly poly Section 8e5e2d1ac4a7: P2 M Ground Theory Heights  Heights Sections Lattice FS Poly Sections lpoly poly Section 8e5e2d1a
-- statement:
--   The P2 M Ground Theory Heights  Heights Sections Lattice FS Poly Sections lpoly poly Section 8e5e2d1ac4a7 construction uses the P2 M Ground Theory Heights  Heights Sections Lattice FS Poly Sections lpoly poly Section 8e5e2d1ac4a7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HomogeneousLocalization/PPolySections.lean#L116-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HomogeneousLocalization/PPolySections.lean#L116-L132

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

theorem P2M_GroundTheory_Heights__Heights_SectionsLatticeFS_PolySections_lpoly_polySection_8e5e2d1ac4a7 {n : ℕ} {P : MvPolynomial (Fin (N + 1)) A} (hP : P ∈ grading A N n) :
    lpoly A N n (ProjScheme.polySection hP) = toLaurent A N P := by sorry

alias «GroundTheory».«Heights₂».«Heights».«SectionsLatticeFS».«PolySections».«lpoly_polySection» := P2M_GroundTheory_Heights__Heights_SectionsLatticeFS_PolySections_lpoly_polySection_8e5e2d1ac4a7
