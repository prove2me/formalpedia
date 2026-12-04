-- Prove2me | Theorems.hex_5d.hex_49.Thm_P2M_PositivityTheory_ThKEnd_Cusp_whit_add__0d23a54f48b0
-- name    : P2M_PositivityTheory_ThKEnd_Cusp_whit_add__0d23a54f48b0
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T12:50:16.667569+00:00
-- url     : https://prove2.me/theorems/5d49b0a5-b546-52ea-a976-504acef3c2ce
-- title:
--   P2 M Positivity Theory Th KEnd Cusp whit add  0d23a54f48b0: P2 M Positivity Theory Th KEnd Cusp whit add  0d23a54f48b0
-- statement:
--   The P2 M Positivity Theory Th KEnd Cusp whit add  0d23a54f48b0 construction uses the P2 M Positivity Theory Th KEnd Cusp whit add  0d23a54f48b0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/CuspidalAverages/AvgEqOfIsAv.lean#L76-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/CuspidalAverages/AvgEqOfIsAv.lean#L76-L86

import Definitions.hex_7c.hex_74.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsGenericOfIsLocComp
import Definitions.hex_b6.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ColumnWhittakerTransformKeepsLaterLaw
import Definitions.hex_47.hex_92.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_SignatureSplitting_RightOfFd
import Definitions.hex_1e.hex_2c.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_CuspidalAverages_AvgEqOfIsAv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open PositivityTheory PositivityTheory.ThKEnd PositivityTheory.ThKEnd.Cusp
open NumberField IsDedekindDomain MeasureTheory Matrix GlobalTheory.CuspRep GlobalTheory.CuspGeneric GlobalTheory.CuspRep.Generic PositivityTheory.ThKEnd.Two
variable {E : Type} [Field E] [NumberField E] {a : ℕ} {ψ : AddChar (Ad E) ℂ}

theorem P2M_PositivityTheory_ThKEnd_Cusp_whit_add__0d23a54f48b0 (hψ : StdPsi ψ) (m : ℕ) : (m < a ∨ m = 0) → ∀ {f f' : GA E a → ℂ}, Pre ψ m f → Pre ψ m f' →
    whit ψ m (fun g => f g + f' g) = fun g => whit ψ m f g + whit ψ m f' g := by sorry

alias «PositivityTheory».«ThKEnd».«Cusp».«whit_add'» := P2M_PositivityTheory_ThKEnd_Cusp_whit_add__0d23a54f48b0
