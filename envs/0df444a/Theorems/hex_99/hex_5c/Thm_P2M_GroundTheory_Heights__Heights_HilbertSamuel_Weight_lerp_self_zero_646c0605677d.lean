-- Prove2me | Theorems.hex_99.hex_5c.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_Weight_lerp_self_zero_646c0605677d
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_Weight_lerp_self_zero_646c0605677d
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:28:23.142302+00:00
-- url     : https://prove2.me/theorems/995c4c06-dc7e-59c8-83bd-bc90a27cffd7
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Weight lerp self zero 646c0605677d: P2 M Ground Theory Heights  Heights Hilbert Samuel Weight lerp self zero 646c0605677d
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Weight lerp self zero 646c0605677d construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Weight lerp self zero 646c0605677d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/LerpSelfZero.lean#L12-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/LerpSelfZero.lean#L12-L15

import Mathlib
import Definitions.hex_29.hex_ae.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBergman
import Definitions.hex_77.hex_1a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_BergmanNorms
import Definitions.hex_46.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_LerpSelfZero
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
open MeasureTheory Set Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_Weight_lerp_self_zero_646c0605677d {D : ℕ} {X : Type} [TopologicalSpace X] {A : FinHolAtlas D X}
    {L : HolLineBundle A} (W : Weight L) : W.lerp W 0 = W := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«Weight».«lerp_self_zero» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_Weight_lerp_self_zero_646c0605677d
