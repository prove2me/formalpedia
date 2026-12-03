-- Prove2me | Theorems.hex_58.hex_cb.Thm_GlobalTheory_T_tower_i5_of_fibre_input
-- name    : GlobalTheory.T.tower_i5_of_fibre_input
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T23:46:32.787441+00:00
-- url     : https://prove2.me/theorems/58cb975c-a323-5472-b7a3-b88712a27589
-- title:
--   T: tower i5 of fibre input
-- statement:
--   The T construction uses the tower i5 of fibre input property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/TowerI5OfFibreInputStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/TowerI5OfFibreInputStatement.lean#L6-L7

import Mathlib
import Definitions.hex_3c.hex_25.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TowerI5OfFibreInput
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_f1.hex_29.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TowerI5OfFibreInputStatement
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

theorem GlobalTheory.T.tower_i5_of_fibre_input : ∀ (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (j k : ℕ) (T : RootTower Ψ (j + 1 + (k + 1))) (II : IntersectionSystem) (R : T.Comp → RootModel Ψ (j + 1 + (k + 1))), IsIntersectionSystem II → HasRef T R → (∀ c, AmpleQ (R c).y (R c).A.a ∧ FlatUnit (R c) ∧ FibreInput (R c)) → T.I5 II := by sorry
