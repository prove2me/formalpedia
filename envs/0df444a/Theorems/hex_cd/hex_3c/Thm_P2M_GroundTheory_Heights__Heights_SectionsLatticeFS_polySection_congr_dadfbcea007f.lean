-- Prove2me | Theorems.hex_cd.hex_3c.Thm_P2M_GroundTheory_Heights__Heights_SectionsLatticeFS_polySection_congr_dadfbcea007f
-- name    : P2M_GroundTheory_Heights__Heights_SectionsLatticeFS_polySection_congr_dadfbcea007f
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T02:33:37.790359+00:00
-- url     : https://prove2.me/theorems/cd3c5dab-b29f-5e46-9719-a17467ba39da
-- title:
--   P2 M Ground Theory Heights  Heights Sections Lattice FS poly Section congr dadfbcea007f: P2 M Ground Theory Heights  Heights Sections Lattice FS poly Section congr dadfbcea007f
-- statement:
--   The P2 M Ground Theory Heights  Heights Sections Lattice FS poly Section congr dadfbcea007f construction uses the P2 M Ground Theory Heights  Heights Sections Lattice FS poly Section congr dadfbcea007f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HomogeneousLocalization/PMonomialBasis.lean#L19-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HomogeneousLocalization/PMonomialBasis.lean#L19-L22

import Mathlib
import Definitions.hex_dc.hex_4e.Def_GroundTheory_HeightsAndTheta_Heights_HomogeneousLocalization_Statements
import Definitions.hex_5e.hex_7d.Def_GroundTheory_HeightsAndTheta_Heights_HomogeneousLocalization_PMonomialBasis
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
open AlgebraicGeometry GroundTheory.Arith.SchemeCoh
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section
open GroundTheory.Heights₂.Heights.SectionsLatticeFS
open ProjScheme

theorem P2M_GroundTheory_Heights__Heights_SectionsLatticeFS_polySection_congr_dadfbcea007f {A : Type u} [CommRing A] {N n : ℕ} {P Q : MvPolynomial (Fin (N + 1)) A}
    (hP : P ∈ ProjSpace.grading A N n) (hQ : Q ∈ ProjSpace.grading A N n) (h : P = Q) :
    polySection hP = polySection hQ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«SectionsLatticeFS».«polySection_congr» := P2M_GroundTheory_Heights__Heights_SectionsLatticeFS_polySection_congr_dadfbcea007f
