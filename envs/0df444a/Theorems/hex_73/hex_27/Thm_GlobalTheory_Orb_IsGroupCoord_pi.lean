-- Prove2me | Theorems.hex_73.hex_27.Thm_GlobalTheory_Orb_IsGroupCoord_pi
-- name    : GlobalTheory.Orb.IsGroupCoord.pi
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T08:23:37.875148+00:00
-- url     : https://prove2.me/theorems/732780b0-3832-5db4-8187-5f1e79404144
-- title:
--   Is Group Coord: pi
-- statement:
--   The Is Group Coord construction uses the pi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsMapInfFinEquivEqProd.lean#L67-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsMapInfFinEquivEqProd.lean#L67-L77

import Mathlib
import Definitions.hex_ab.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsAuxiliaryPlaceNotMemFinset
import Definitions.hex_9e.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsMapInfFinEquivEqProd
import Theorems.hex_42.hex_2e.Thm_GlobalTheory_AutomorphicL2Unitary_hasCompactSupport_starFn

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter GlobalTheory.AdelicU GlobalTheory.SplitWeil NumberField
open GlobalTheory.AutomorphicL2Unitary (conv starFn hasCompactSupport_starFn)
open scoped Topology ComplexConjugate ContDiff Manifold
noncomputable section
open GlobalTheory GlobalTheory.Orb
variable {H X : Type} [Group H] [TopologicalSpace H] [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem GlobalTheory.Orb.IsGroupCoord.pi {I : Type} [Fintype I] {Y : I → Type} [∀ j, NormedAddCommGroup (Y j)]
    [∀ j, NormedSpace ℝ (Y j)] {c : ∀ j, H → Y j} (h : ∀ j, IsGroupCoord (c j)) :
    IsGroupCoord fun g j => c j g := by sorry
