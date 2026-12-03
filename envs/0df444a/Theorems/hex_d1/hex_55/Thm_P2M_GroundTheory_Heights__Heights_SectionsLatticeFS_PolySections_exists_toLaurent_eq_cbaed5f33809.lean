-- Prove2me | Theorems.hex_d1.hex_55.Thm_P2M_GroundTheory_Heights__Heights_SectionsLatticeFS_PolySections_exists_toLaurent_eq_cbaed5f33809
-- name    : P2M_GroundTheory_Heights__Heights_SectionsLatticeFS_PolySections_exists_toLaurent_eq_cbaed5f33809
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T02:34:19.518796+00:00
-- url     : https://prove2.me/theorems/d155fe3d-d15f-5d39-972f-ba4de528bc19
-- title:
--   P2 M Ground Theory Heights  Heights Sections Lattice FS Poly Sections exists to Laurent eq cbaed5f33809: P2 M Ground Theory Heights  Heights Sections Lattice FS Poly Sections exists to Laurent eq cbae
-- statement:
--   The P2 M Ground Theory Heights  Heights Sections Lattice FS Poly Sections exists to Laurent eq cbaed5f33809 construction uses the P2 M Ground Theory Heights  Heights Sections Lattice FS Poly Sections exists to Laurent eq cbaed5f33809 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HomogeneousLocalization/PPolySections.lean#L37-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HomogeneousLocalization/PPolySections.lean#L37-L79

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

theorem P2M_GroundTheory_Heights__Heights_SectionsLatticeFS_PolySections_exists_toLaurent_eq_cbaed5f33809 {n : ℕ} {ℓ : Laurent A N} (hℓ : ∀ j, ℓ ∈ LDeg A {j} (n : ℤ)) :
    ∃ P ∈ grading A N n, toLaurent A N P = ℓ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«SectionsLatticeFS».«PolySections».«exists_toLaurent_eq» := P2M_GroundTheory_Heights__Heights_SectionsLatticeFS_PolySections_exists_toLaurent_eq_cbaed5f33809
