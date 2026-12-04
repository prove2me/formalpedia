-- Prove2me | Theorems.hex_c3.hex_2c.Thm_GlobalTheory_T_tower_i6_of_reference
-- name    : GlobalTheory.T.tower_i6_of_reference
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T23:46:31.163333+00:00
-- url     : https://prove2.me/theorems/c32c9eb4-c65d-5be6-b0e7-d36620c8c849
-- title:
--   T: tower i6 of reference
-- statement:
--   The T construction uses the tower i6 of reference property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/TowerI6OfReferenceStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/TowerI6OfReferenceStatement.lean#L6-L7

import Mathlib
import Definitions.hex_07.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TowerI6OfReference
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_96.hex_73.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TowerI6OfReferenceStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Small GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.Ht
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.tower_i6_of_reference : ∀ (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N : ℕ) (T : RootTower Ψ N) (II : IntersectionSystem) (R : T.Comp → RootModel Ψ N), IsIntersectionSystem II → HasRef T R → T.I6 II := by sorry
