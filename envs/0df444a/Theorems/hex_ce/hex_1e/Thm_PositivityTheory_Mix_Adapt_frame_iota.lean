-- Prove2me | Theorems.hex_ce.hex_1e.Thm_PositivityTheory_Mix_Adapt_frame_iota
-- name    : PositivityTheory.Mix.Adapt.frame_iota
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T22:54:19.708605+00:00
-- url     : https://prove2.me/theorems/ce1e8c0c-d224-5230-a35a-39f2f39b1f3d
-- title:
--   Adapt: frame iota
-- statement:
--   The Adapt construction uses the frame iota property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/MixedModels/PlaneC.lean#L54-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/MixedModels/PlaneC.lean#L54-L55

import Definitions.hex_66.hex_20.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_MixedModels_AdaptC
import Definitions.hex_a5.hex_90.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_MixedModels_PlaneC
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
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
open PositivityTheory PositivityTheory.Mix PositivityTheory.Mix.Adapt
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n n₁ d : ℕ} {H : Plane E n n₁}
omit [NumberField E]

theorem PositivityTheory.Mix.Adapt.frame_iota (z : Matrix (Fin n₁) (Fin d) (AE F E)) : incM F (frame H) * what₂ z 0 0 = incM F H.ι * z := by sorry
