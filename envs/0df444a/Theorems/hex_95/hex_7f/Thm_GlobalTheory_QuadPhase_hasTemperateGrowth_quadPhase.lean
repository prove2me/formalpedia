-- Prove2me | Theorems.hex_95.hex_7f.Thm_GlobalTheory_QuadPhase_hasTemperateGrowth_quadPhase
-- name    : GlobalTheory.QuadPhase.hasTemperateGrowth_quadPhase
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T07:51:07.923421+00:00
-- url     : https://prove2.me/theorems/957fa4ba-c64f-5e17-983f-5dd8ba37e636
-- title:
--   Quad Phase: has Temperate Growth quad Phase
-- statement:
--   The Quad Phase construction uses the has Temperate Growth quad Phase property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GaussianTemperateGrowth.lean#L8-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GaussianTemperateGrowth.lean#L8-L23

import Mathlib
import Definitions.hex_45.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrPApply
import Definitions.hex_15.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchroedingerPreservesSchwartzReal
import Definitions.hex_9a.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaussianTemperateGrowth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.ArchSch
open GlobalTheory GlobalTheory.QuadPhase

theorem GlobalTheory.QuadPhase.hasTemperateGrowth_quadPhase : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (Q : LinearMap.BilinForm ℝ V)
    (L : V →ₗ[ℝ] ℝ) (c : ℝ), Function.HasTemperateGrowth (fun x : V => ech (Q x x + L x + c)) := by sorry
