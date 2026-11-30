-- Prove2me | Theorems.hex_b4.hex_17.Thm_PositivityTheory_ThKEnd_Cusp_isAv_transport
-- name    : PositivityTheory.ThKEnd.Cusp.isAv_transport
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T05:25:27.686287+00:00
-- url     : https://prove2.me/theorems/b41768ba-325a-5b57-8779-896acf03f590
-- title:
--   Cusp: is Av transport
-- statement:
--   The Cusp construction uses the is Av transport property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/CuspidalAverages/StageB.lean#L9-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/CuspidalAverages/StageB.lean#L9-L21

import Definitions.hex_47.hex_92.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_SignatureSplitting_RightOfFd
import Definitions.hex_d4.hex_ca.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_CuspidalAverages_StageB
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKEnd PositivityTheory.ThKEnd.Cusp
open MeasureTheory PositivityTheory.ThKEnd.Two

theorem PositivityTheory.ThKEnd.Cusp.isAv_transport {A B H : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A] [MeasurableSpace A] [BorelSpace A]
    [Group B] [TopologicalSpace B] [IsTopologicalGroup B] [MeasurableSpace B] [BorelSpace B] [Mul H] {Γ : Subgroup A} {Δ : Subgroup B}
    (e : A ≃ₜ* B) (he : ∀ x, e x ∈ Δ ↔ x ∈ Γ) {ι : B → H} {f c : H → ℂ} (h : IsAv Δ ι f c) : IsAv Γ (fun x => ι (e x)) f c := by sorry
