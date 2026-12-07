-- Prove2me | Theorems.hex_d9.hex_7a.Thm_PositivityTheory_ThKG_Loc_Bump_dom_int
-- name    : PositivityTheory.ThKG.Loc.Bump.dom_int
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T15:52:50.470256+00:00
-- url     : https://prove2.me/theorems/d97a8892-4e4f-54cb-9a4d-7bd4edec282e
-- title:
--   Bump: dom int
-- statement:
--   The Bump construction uses the dom int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/ArchimedeanBumps/SliceMain.lean#L64-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/ArchimedeanBumps/SliceMain.lean#L64-L82

import Definitions.hex_d9.hex_50.Def_Development_WeilBound_ThetaLifts_LocalTheory_ArchimedeanBumps_SliceLine
import Definitions.hex_ac.hex_0d.Def_Development_WeilBound_ThetaLifts_FrameEstimates_GrpTop
import Definitions.hex_4b.hex_9d.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_ExistsMaximalCompactInfinite
import Definitions.hex_70.hex_35.Def_Development_WeilBound_ThetaLifts_LocalTheory_ArchimedeanBumps_SliceMain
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

theorem PositivityTheory.ThKG.Loc.Bump.dom_int {ι : Type} [Fintype ι] (z : ℕ) : ∃ N : ℕ,
    Integrable (fun c : ι → ℂ => (∏ w, ‖c w‖ ^ 2) ^ z / (1 + ‖c‖) ^ N) ∧ 0 < ∫ c : ι → ℂ, (∏ w, ‖c w‖ ^ 2) ^ z / (1 + ‖c‖) ^ N := by sorry
