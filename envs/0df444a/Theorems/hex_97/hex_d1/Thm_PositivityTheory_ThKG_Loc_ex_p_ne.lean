-- Prove2me | Theorems.hex_97.hex_d1.Thm_PositivityTheory_ThKG_Loc_ex_p_ne
-- name    : PositivityTheory.ThKG.Loc.ex_p_ne
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T16:21:52.078241+00:00
-- url     : https://prove2.me/theorems/97d165cc-c322-5086-aeb4-4e833d43e541
-- title:
--   Loc: ex p ne
-- statement:
--   The Loc construction uses the ex p ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/StepFacEq.lean#L79-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/StepFacEq.lean#L79-L83

import Definitions.hex_d2.hex_5c.Def_Development_WeilBound_ThetaLifts_LocalTheory_MemPolData
import Definitions.hex_4d.hex_38.Def_Development_WeilBound_ThetaLifts_LocalTheory_StepFacEq
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.Loc
open scoped TensorProduct NNReal Matrix nonZeroDivisors
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
open PositivityTheory.ThKF
open scoped Classical
variable {B : Base F E}

theorem PositivityTheory.ThKG.Loc.ex_p_ne {A P : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup P] [Module ℂ P] [Nontrivial P] {p : A →ₗ[ℂ] P} {S : Submodule ℂ A}
    (h : S.map p = ⊤) : ∃ x ∈ S, p x ≠ 0 := by sorry
