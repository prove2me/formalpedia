-- Prove2me | Theorems.hex_b3.hex_23.Thm_PositivityTheory_ThKG_Loc_Bump_kAt_cpt
-- name    : PositivityTheory.ThKG.Loc.Bump.kAt_cpt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T15:52:52.173484+00:00
-- url     : https://prove2.me/theorems/b3235535-e528-5784-889a-d45fe0c881ab
-- title:
--   Bump: k At cpt
-- statement:
--   The Bump construction uses the k At cpt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/ArchimedeanBumps/SliceMain.lean#L112-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/ArchimedeanBumps/SliceMain.lean#L112-L130

import Definitions.hex_d9.hex_50.Def_Development_WeilBound_ThetaLifts_LocalTheory_ArchimedeanBumps_SliceLine
import Definitions.hex_ac.hex_0d.Def_Development_WeilBound_ThetaLifts_FrameEstimates_GrpTop
import Definitions.hex_4b.hex_9d.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_ExistsMaximalCompactInfinite
import Definitions.hex_70.hex_35.Def_Development_WeilBound_ThetaLifts_LocalTheory_ArchimedeanBumps_SliceMain
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
variable {n d n₁ d₁ : ℕ} {X : Spc F E n} {W : Spc F E d} {X₁ : Spc F E n₁} {W₁ : Spc F E d₁} {B : Base F E}

theorem PositivityTheory.ThKG.Loc.Bump.kAt_cpt (hS : StabEx) (hB : B.IsGood σ) {r s} (hX : X.IsHerm σ B r s) {K : Subgroup (UA σ X.J)} (hK : IsStab B K) :
    IsCompact (kAt K (evI F) : Set (UA σ X.J)) := by sorry
