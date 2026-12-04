-- Prove2me | Theorems.hex_db.hex_2d.Thm_P2M_PositivityTheory_ThK_Close_continuous_chrW__b45964e6f930
-- name    : P2M_PositivityTheory_ThK_Close_continuous_chrW__b45964e6f930
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T11:51:41.180258+00:00
-- url     : https://prove2.me/theorems/db2d1112-2b6e-5728-b9cb-7119a75a963b
-- title:
--   P2 M Positivity Theory Th K Close continuous chr W  b45964e6f930: P2 M Positivity Theory Th K Close continuous chr W  b45964e6f930
-- statement:
--   The P2 M Positivity Theory Th K Close continuous chr W  b45964e6f930 construction uses the P2 M Positivity Theory Th K Close continuous chr W  b45964e6f930 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/WeilDomination/ExistsUnitChrWNe.lean#L13-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/WeilDomination/ExistsUnitChrWNe.lean#L13-L16

import Definitions.hex_70.hex_4c.Def_Development_WeilBound_ThetaLifts_WeilDomination_FacNeGauss
import Definitions.hex_84.hex_84.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsSplitChartOne
import Definitions.hex_c1.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RamificationIdxEqOneOfIsSquare
import Definitions.hex_4e.hex_9f.Def_Development_WeilBound_ThetaLifts_WeilDomination_ExistsUnitChrWNe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThK PositivityTheory.ThK.Close
open NumberField IsDedekindDomain GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {v : Pl F}

theorem P2M_PositivityTheory_ThK_Close_continuous_chrW__b45964e6f930 {χ : Chr F E} (hχ : Continuous χ) (τ : E →ₐ[F] Fv F v) :
    Continuous fun x => (chrW χ τ x : ℂ) := by sorry

alias «PositivityTheory».«ThK».«Close».«continuous_chrW'» := P2M_PositivityTheory_ThK_Close_continuous_chrW__b45964e6f930
