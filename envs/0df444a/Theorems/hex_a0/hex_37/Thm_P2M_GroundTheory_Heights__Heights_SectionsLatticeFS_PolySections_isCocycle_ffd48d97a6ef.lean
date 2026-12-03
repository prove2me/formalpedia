-- Prove2me | Theorems.hex_a0.hex_37.Thm_P2M_GroundTheory_Heights__Heights_SectionsLatticeFS_PolySections_isCocycle_ffd48d97a6ef
-- name    : P2M_GroundTheory_Heights__Heights_SectionsLatticeFS_PolySections_isCocycle_ffd48d97a6ef
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T02:34:19.765882+00:00
-- url     : https://prove2.me/theorems/a0375680-d13d-58e3-ade1-404ec34c4277
-- title:
--   P2 M Ground Theory Heights  Heights Sections Lattice FS Poly Sections is Cocycle ffd48d97a6ef: P2 M Ground Theory Heights  Heights Sections Lattice FS Poly Sections is Cocycle ffd48d97a6ef
-- statement:
--   The P2 M Ground Theory Heights  Heights Sections Lattice FS Poly Sections is Cocycle ffd48d97a6ef construction uses the P2 M Ground Theory Heights  Heights Sections Lattice FS Poly Sections is Cocycle ffd48d97a6ef property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HomogeneousLocalization/PPolySections.lean#L86-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HomogeneousLocalization/PPolySections.lean#L86-L88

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

theorem P2M_GroundTheory_Heights__Heights_SectionsLatticeFS_PolySections_isCocycle_ffd48d97a6ef (n : ℕ) (s : (ProjScheme.self A N).H0 (ProjScheme.twistN A N n)) :
    d _ _ 0 (globalCocycle (twistAb A N n) (cover A N) s).1 = 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«SectionsLatticeFS».«PolySections».«isCocycle» := P2M_GroundTheory_Heights__Heights_SectionsLatticeFS_PolySections_isCocycle_ffd48d97a6ef
