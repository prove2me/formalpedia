-- Prove2me | Theorems.hex_8f.hex_0b.Thm_PositivityTheory_Mix_T_extend_by_zero_schwartzBruhat_map
-- name    : PositivityTheory.Mix.T.extend_by_zero_schwartzBruhat_map
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T11:57:13.20836+00:00
-- url     : https://prove2.me/theorems/8f0bf336-c15b-5112-9f1c-c4c697cff8a2
-- title:
--   T: extend by zero schwartz Bruhat map
-- statement:
--   The T construction uses the extend by zero schwartz Bruhat map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/MixedModels/MixedModelPlanes/ExtendByZeroSchwartzBruhatMap.lean#L7-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/MixedModels/MixedModelPlanes/ExtendByZeroSchwartzBruhatMap.lean#L7-L9

import Definitions.hex_df.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtendByZeroSchwartzBruhatMap
import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_d2.hex_84.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_MixedModels_MixedModelPlanes_ExtendByZeroSchwartzBruhatMap
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK

theorem PositivityTheory.Mix.T.extend_by_zero_schwartzBruhat_map : ∀ (F : Type) [Field F] [NumberField F] {κ₁ κ : Type} [Fintype κ₁] [Fintype κ] (j : κ₁ → κ), Function.Injective j →
    ∀ v : Pl F, (SB (κ → Fv F v)).map (LinearMap.funLeft ℂ ℂ (fun y : κ₁ → Fv F v => Function.extend j y 0)) = SB (κ₁ → Fv F v) := by sorry
