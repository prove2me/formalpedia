-- Prove2me | Theorems.hex_b9.hex_53.Thm_P2M_GroundTheory_Heights__Heights_SectionsLatticeFS_PolySections_toLaurent_mem_LDeg_c886575f94fb
-- name    : P2M_GroundTheory_Heights__Heights_SectionsLatticeFS_PolySections_toLaurent_mem_LDeg_c886575f94fb
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T02:34:20.858705+00:00
-- url     : https://prove2.me/theorems/b9539bc0-acf8-52d1-b75b-182a908ced2b
-- title:
--   P2 M Ground Theory Heights  Heights Sections Lattice FS Poly Sections to Laurent mem LDeg c886575f94fb: P2 M Ground Theory Heights  Heights Sections Lattice FS Poly Sections to Laurent mem LDeg c88657
-- statement:
--   The P2 M Ground Theory Heights  Heights Sections Lattice FS Poly Sections to Laurent mem LDeg c886575f94fb construction uses the P2 M Ground Theory Heights  Heights Sections Lattice FS Poly Sections to Laurent mem LDeg c886575f94fb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HomogeneousLocalization/PPolySections.lean#L25-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HomogeneousLocalization/PPolySections.lean#L25-L35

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

theorem P2M_GroundTheory_Heights__Heights_SectionsLatticeFS_PolySections_toLaurent_mem_LDeg_c886575f94fb {n : ℕ} {P : MvPolynomial (Fin (N + 1)) A} (hP : P ∈ grading A N n)
    (s : Set (Fin (N + 1))) : toLaurent A N P ∈ LDeg A s n := by sorry

alias «GroundTheory».«Heights₂».«Heights».«SectionsLatticeFS».«PolySections».«toLaurent_mem_LDeg» := P2M_GroundTheory_Heights__Heights_SectionsLatticeFS_PolySections_toLaurent_mem_LDeg_c886575f94fb
