-- Prove2me | Theorems.hex_58.hex_f8.Thm_P2M_GroundTheory_Heights__Heights_SectionsLatticeFS_PolySections_polySection_smul_ca7f4bb931eb
-- name    : P2M_GroundTheory_Heights__Heights_SectionsLatticeFS_PolySections_polySection_smul_ca7f4bb931eb
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T02:34:21.935284+00:00
-- url     : https://prove2.me/theorems/58f80ff7-b5c2-593b-8423-e323548b80e5
-- title:
--   P2 M Ground Theory Heights  Heights Sections Lattice FS Poly Sections poly Section smul ca7f4bb931eb: P2 M Ground Theory Heights  Heights Sections Lattice FS Poly Sections poly Section smul ca7f4bb931
-- statement:
--   The P2 M Ground Theory Heights  Heights Sections Lattice FS Poly Sections poly Section smul ca7f4bb931eb construction uses the P2 M Ground Theory Heights  Heights Sections Lattice FS Poly Sections poly Section smul ca7f4bb931eb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HomogeneousLocalization/PPolySections.lean#L141-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HomogeneousLocalization/PPolySections.lean#L141-L150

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

theorem P2M_GroundTheory_Heights__Heights_SectionsLatticeFS_PolySections_polySection_smul_ca7f4bb931eb {n : ℕ} (a : A) {P : MvPolynomial (Fin (N + 1)) A} (hP : P ∈ grading A N n)
    (haP : a • P ∈ grading A N n) :
    ProjScheme.polySection haP = a • ProjScheme.polySection hP := by sorry

alias «GroundTheory».«Heights₂».«Heights».«SectionsLatticeFS».«PolySections».«polySection_smul» := P2M_GroundTheory_Heights__Heights_SectionsLatticeFS_PolySections_polySection_smul_ca7f4bb931eb
