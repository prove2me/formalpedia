-- Prove2me | Theorems.hex_b9.hex_76.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_log_card_le_of_injective_08df2606f40c
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_log_card_le_of_injective_08df2606f40c
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:28:00.250512+00:00
-- url     : https://prove2.me/theorems/b97634c7-56b2-5828-b7f2-b321ecaaed43
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel log card le of injective 08df2606f40c: P2 M Ground Theory Heights  Heights Hilbert Samuel log card le of injective 08df2606f40c
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel log card le of injective 08df2606f40c construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel log card le of injective 08df2606f40c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/UnipotentCharacter.lean#L77-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/UnipotentCharacter.lean#L77-L91

import Mathlib
import Definitions.hex_04.hex_3d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsEuclideanSections
import Definitions.hex_77.hex_5e.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PLatticeCount
import Definitions.hex_aa.hex_d0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSmallBallVolume
import Definitions.hex_4e.hex_c2.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_UnipotentCharacter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry Filter Asymptotics Module
noncomputable section
variable {r : ℕ}

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_log_card_le_of_injective_08df2606f40c {α : Type*} {V : Type*} [NormedAddCommGroup V] [Module ℤ V]
    (L : Submodule ℤ V) (f : α → V) (hf : Function.Injective f) (hmem : ∀ a, f a ∈ L ∧ ‖f a‖ ≤ 1)
    (hfin : {x | x ∈ L ∧ ‖x‖ ≤ (1 : ℝ)}.Finite) :
    Real.log (Nat.card α) ≤ Real.log ({x | x ∈ L ∧ ‖x‖ ≤ (1 : ℝ)}.ncard : ℝ) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«log_card_le_of_injective» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_log_card_le_of_injective_08df2606f40c
