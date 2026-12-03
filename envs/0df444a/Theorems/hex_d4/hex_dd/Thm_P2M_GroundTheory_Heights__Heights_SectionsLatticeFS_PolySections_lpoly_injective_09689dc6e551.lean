-- Prove2me | Theorems.hex_d4.hex_dd.Thm_P2M_GroundTheory_Heights__Heights_SectionsLatticeFS_PolySections_lpoly_injective_09689dc6e551
-- name    : P2M_GroundTheory_Heights__Heights_SectionsLatticeFS_PolySections_lpoly_injective_09689dc6e551
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T02:34:20.196321+00:00
-- url     : https://prove2.me/theorems/d4dde96b-4325-5f46-8275-5c11b1cd7cd6
-- title:
--   P2 M Ground Theory Heights  Heights Sections Lattice FS Poly Sections lpoly injective 09689dc6e551: P2 M Ground Theory Heights  Heights Sections Lattice FS Poly Sections lpoly injective 09689dc6e551
-- statement:
--   The P2 M Ground Theory Heights  Heights Sections Lattice FS Poly Sections lpoly injective 09689dc6e551 construction uses the P2 M Ground Theory Heights  Heights Sections Lattice FS Poly Sections lpoly injective 09689dc6e551 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HomogeneousLocalization/PPolySections.lean#L96-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HomogeneousLocalization/PPolySections.lean#L96-L105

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

theorem P2M_GroundTheory_Heights__Heights_SectionsLatticeFS_PolySections_lpoly_injective_09689dc6e551 (n : ℕ) : Function.Injective (lpoly A N n) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«SectionsLatticeFS».«PolySections».«lpoly_injective» := P2M_GroundTheory_Heights__Heights_SectionsLatticeFS_PolySections_lpoly_injective_09689dc6e551
