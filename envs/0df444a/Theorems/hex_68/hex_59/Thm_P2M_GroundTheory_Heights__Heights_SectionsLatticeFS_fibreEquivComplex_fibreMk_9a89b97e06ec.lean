-- Prove2me | Theorems.hex_68.hex_59.Thm_P2M_GroundTheory_Heights__Heights_SectionsLatticeFS_fibreEquivComplex_fibreMk_9a89b97e06ec
-- name    : P2M_GroundTheory_Heights__Heights_SectionsLatticeFS_fibreEquivComplex_fibreMk_9a89b97e06ec
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T02:34:20.466622+00:00
-- url     : https://prove2.me/theorems/685985e4-d515-54d3-9508-28fa28c5de03
-- title:
--   P2 M Ground Theory Heights  Heights Sections Lattice FS fibre Equiv Complex fibre Mk 9a89b97e06ec: P2 M Ground Theory Heights  Heights Sections Lattice FS fibre Equiv Complex fibre Mk 9a89b97e06ec
-- statement:
--   The P2 M Ground Theory Heights  Heights Sections Lattice FS fibre Equiv Complex fibre Mk 9a89b97e06ec construction uses the P2 M Ground Theory Heights  Heights Sections Lattice FS fibre Equiv Complex fibre Mk 9a89b97e06ec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HomogeneousLocalization/PFSCoord.lean#L75-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HomogeneousLocalization/PFSCoord.lean#L75-L81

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

theorem P2M_GroundTheory_Heights__Heights_SectionsLatticeFS_fibreEquivComplex_fibreMk_9a89b97e06ec {X : Scheme.{u}} {L : X.Modules} {p : X} {φ : locRing X p →+* ℂ}
    {U : X.Opens} (hp : p ∈ U) {e : ((preMod X).obj L).obj (op U)}
    (he : IsBasisOn ((preMod X).obj L) U e) (r : locRing X p) :
    fibreEquivComplex φ hp he (fibreMk L φ 1 (r • germM hp e)) = φ r := by sorry

alias «GroundTheory».«Heights₂».«Heights».«SectionsLatticeFS».«fibreEquivComplex_fibreMk» := P2M_GroundTheory_Heights__Heights_SectionsLatticeFS_fibreEquivComplex_fibreMk_9a89b97e06ec
