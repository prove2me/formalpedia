-- Prove2me | Theorems.hex_8c.hex_e7.Thm_P2M_GroundTheory_Heights__Heights_SectionsLatticeFS_PolySections_proof_2b411e65ec2c
-- name    : P2M_GroundTheory_Heights__Heights_SectionsLatticeFS_PolySections_proof_2b411e65ec2c
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T02:34:21.187941+00:00
-- url     : https://prove2.me/theorems/8ce7436e-71df-5c44-a612-83f96a7d7584
-- title:
--   P2 M Ground Theory Heights  Heights Sections Lattice FS Poly Sections proof 2b411e65ec2c: P2 M Ground Theory Heights  Heights Sections Lattice FS Poly Sections proof 2b411e65ec2c
-- statement:
--   The P2 M Ground Theory Heights  Heights Sections Lattice FS Poly Sections proof 2b411e65ec2c construction uses the P2 M Ground Theory Heights  Heights Sections Lattice FS Poly Sections proof 2b411e65ec2c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HomogeneousLocalization/PPolySections.lean#L152-L168
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HomogeneousLocalization/PPolySections.lean#L152-L168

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

theorem P2M_GroundTheory_Heights__Heights_SectionsLatticeFS_PolySections_proof_2b411e65ec2c : SectionsLatticeFS.PolySections.Statement.{u} := by sorry

alias «GroundTheory».«Heights₂».«Heights».«SectionsLatticeFS».«PolySections».«proof» := P2M_GroundTheory_Heights__Heights_SectionsLatticeFS_PolySections_proof_2b411e65ec2c
