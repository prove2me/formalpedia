-- Prove2me | Theorems.hex_82.hex_a6.Thm_PositivityTheory_ThKG_Loc_Bump_joint_cont
-- name    : PositivityTheory.ThKG.Loc.Bump.joint_cont
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T15:52:53.886104+00:00
-- url     : https://prove2.me/theorems/82a661b8-8c6d-528b-ab1f-22083190014d
-- title:
--   Bump: joint cont
-- statement:
--   The Bump construction uses the joint cont property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/ArchimedeanBumps/SliceMain.lean#L44-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/ArchimedeanBumps/SliceMain.lean#L44-L62

import Definitions.hex_d9.hex_50.Def_Development_WeilBound_ThetaLifts_LocalTheory_ArchimedeanBumps_SliceLine
import Definitions.hex_ac.hex_0d.Def_Development_WeilBound_ThetaLifts_FrameEstimates_GrpTop
import Definitions.hex_4b.hex_9d.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_ExistsMaximalCompactInfinite
import Definitions.hex_70.hex_35.Def_Development_WeilBound_ThetaLifts_LocalTheory_ArchimedeanBumps_SliceMain
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA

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
open PositivityTheory.ThKG.Loc.Cone PositivityTheory.ThKCT PositivityTheory.ThKF
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem PositivityTheory.ThKG.Loc.Bump.joint_cont {V V₁ : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup V₁] [NormedSpace ℝ V₁]
    {K C : Type} [TopologicalSpace K] [TopologicalSpace C] (A : C → SchwartzMap V ℂ →L[ℂ] SchwartzMap V₁ ℂ)
    (hA : ∀ g, Continuous fun c => A c g)
    (hb : ∀ q : Seminorm ℂ (SchwartzMap V₁ ℂ), Continuous q → ∃ p : Seminorm ℂ (SchwartzMap V ℂ), Continuous p ∧ ∀ c g, q (A c g) ≤ p g)
    (g : K → SchwartzMap V ℂ) (hg : Continuous g) : Continuous fun x : K × C => A x.2 (g x.1) := by sorry
