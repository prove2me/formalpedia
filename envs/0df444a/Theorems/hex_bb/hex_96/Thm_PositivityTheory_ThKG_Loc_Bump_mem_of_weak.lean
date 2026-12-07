-- Prove2me | Theorems.hex_bb.hex_96.Thm_PositivityTheory_ThKG_Loc_Bump_mem_of_weak
-- name    : PositivityTheory.ThKG.Loc.Bump.mem_of_weak
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:46:44.700474+00:00
-- url     : https://prove2.me/theorems/bb9610f6-e529-545e-8434-944250b449c7
-- title:
--   Bump: mem of weak
-- statement:
--   The Bump construction uses the mem of weak property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/ArchimedeanBumps/SlicePol.lean#L16-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/ArchimedeanBumps/SlicePol.lean#L16-L36

import Definitions.hex_70.hex_35.Def_Development_WeilBound_ThetaLifts_LocalTheory_ArchimedeanBumps_SliceMain
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_f9.hex_1c.Def_Development_WeilBound_ThetaLifts_LocalTheory_ArchimedeanBumps_SlicePol
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.Loc PositivityTheory.ThKG.Loc.Bump
open scoped TensorProduct NNReal Matrix nonZeroDivisors Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open PositivityTheory.ThKG.Loc.Cone PositivityTheory.ThKCT PositivityTheory.ThKF GlobalTheory.RealLift GlobalTheory.FockAlg
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem PositivityTheory.ThKG.Loc.Bump.mem_of_weak {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (U : Submodule ℂ (SchwartzMap V ℂ)) [FiniteDimensional ℂ U]
    {x : SchwartzMap V ℂ} (h : ∀ l : SchwartzMap V ℂ →L[ℂ] ℂ, (∀ y ∈ U, l y = 0) → l x = 0) : x ∈ U := by sorry
