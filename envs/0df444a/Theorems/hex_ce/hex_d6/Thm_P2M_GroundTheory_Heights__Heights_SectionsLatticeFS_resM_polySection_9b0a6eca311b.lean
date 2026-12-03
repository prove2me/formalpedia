-- Prove2me | Theorems.hex_ce.hex_d6.Thm_P2M_GroundTheory_Heights__Heights_SectionsLatticeFS_resM_polySection_9b0a6eca311b
-- name    : P2M_GroundTheory_Heights__Heights_SectionsLatticeFS_resM_polySection_9b0a6eca311b
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T02:34:20.542678+00:00
-- url     : https://prove2.me/theorems/ced6e3e9-d47e-5325-b2f8-2287382c2f4f
-- title:
--   P2 M Ground Theory Heights  Heights Sections Lattice FS res M poly Section 9b0a6eca311b: P2 M Ground Theory Heights  Heights Sections Lattice FS res M poly Section 9b0a6eca311b
-- statement:
--   The P2 M Ground Theory Heights  Heights Sections Lattice FS res M poly Section 9b0a6eca311b construction uses the P2 M Ground Theory Heights  Heights Sections Lattice FS res M poly Section 9b0a6eca311b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HomogeneousLocalization/PFSCoord.lean#L30-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HomogeneousLocalization/PFSCoord.lean#L30-L49

import Mathlib
import Definitions.hex_dc.hex_4e.Def_GroundTheory_HeightsAndTheta_Heights_HomogeneousLocalization_Statements
import Definitions.hex_3a.hex_b2.Def_GroundTheory_HeightsAndTheta_Heights_HomogeneousLocalization_PFSCoord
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
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section
open GroundTheory.Heights₂.Heights.SectionsLatticeFS
open ProjScheme
variable {A : Type u} [CommRing A] {N : ℕ}

theorem P2M_GroundTheory_Heights__Heights_SectionsLatticeFS_resM_polySection_9b0a6eca311b {n : ℕ} {P : MvPolynomial (Fin (N + 1)) A} (hP : P ∈ ProjSpace.grading A N n)
    (j : Fin (N + 1)) :
    resM ((preMod (self A N).X).obj (twistN A N n)) le_top
        (polySection hP : ((preMod (self A N).X).obj (twistN A N n)).obj (op ⊤)) =
      fracOn hP j • stdFrame A j n := by sorry

alias «GroundTheory».«Heights₂».«Heights».«SectionsLatticeFS».«resM_polySection» := P2M_GroundTheory_Heights__Heights_SectionsLatticeFS_resM_polySection_9b0a6eca311b
