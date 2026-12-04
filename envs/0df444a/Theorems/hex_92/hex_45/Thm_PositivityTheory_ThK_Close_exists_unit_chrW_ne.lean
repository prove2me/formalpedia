-- Prove2me | Theorems.hex_92.hex_45.Thm_PositivityTheory_ThK_Close_exists_unit_chrW_ne
-- name    : PositivityTheory.ThK.Close.exists_unit_chrW_ne
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T12:06:51.159028+00:00
-- url     : https://prove2.me/theorems/9245c05e-79b8-53ac-b629-293d8af67dad
-- title:
--   Close: exists unit chr W ne
-- statement:
--   The Close construction uses the exists unit chr W ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/WeilDomination/ExistsUnitChrWNe.lean#L18-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/WeilDomination/ExistsUnitChrWNe.lean#L18-L34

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

theorem PositivityTheory.ThK.Close.exists_unit_chrW_ne {χ : Chr F E} (τ : E →ₐ[F] Fv F v) (h : ¬ UnrAt χ (splitPrime τ)) :
    ∃ x : (Fv F v)ˣ, (x : Fv F v) ∈ v.adicCompletionIntegers F ∧
      ((x⁻¹ : (Fv F v)ˣ) : Fv F v) ∈ v.adicCompletionIntegers F ∧ chrW χ τ x ≠ 1 := by sorry
