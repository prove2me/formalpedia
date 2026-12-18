-- Prove2me | Theorems.hex_a7.hex_76.Thm_GlobalTheory_Vert_Model_fnFld_closure_eq_top
-- name    : GlobalTheory.Vert.Model.fnFld_closure_eq_top
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T19:26:20.056133+00:00
-- url     : https://prove2.me/theorems/a776be0d-bcdd-53d5-a9e5-56eceb7710a9
-- title:
--   Model: fn Fld closure eq top
-- statement:
--   The Model construction uses the fn Fld closure eq top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RelativeDimClosedImmersionProduct.lean#L48-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RelativeDimClosedImmersionProduct.lean#L48-L79

import Mathlib
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_91.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ResidueFieldMapCompCongr
import Definitions.hex_4b.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelFunctionFieldTrdegEqRelDimStatement
import Definitions.hex_47.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrdegCompositumLeStatement
import Definitions.hex_56.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackResidueFieldsGenerateStatement
import Definitions.hex_cd.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosedImmersionResidueFieldSurjectiveStatement
import Definitions.hex_e4.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelativeDimClosedImmersionProduct
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_1d.hex_5e.Thm_GlobalTheory_SS_OrdProd_InSpan_closure
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry
open GlobalTheory GlobalTheory.Vert GlobalTheory.Vert.Model

theorem GlobalTheory.Vert.Model.fnFld_closure_eq_top : ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    (B B₁ B₂ Z : GlobalTheory.Vert.Model O) (f₁ : GlobalTheory.Vert.Model.Hom B₁ B) (f₂ : GlobalTheory.Vert.Model.Hom B₂ B)
    (h₁ : GlobalTheory.Vert.Model.Hom Z B₁) (h₂ : GlobalTheory.Vert.Model.Hom Z B₂) (w : h₁.f ≫ f₁.f = h₂.f ≫ f₂.f),
    IsClosedImmersion (pullback.lift h₁.f h₂.f w) →
      Subfield.closure (Set.range h₁.fnMap ∪ Set.range h₂.fnMap) = ⊤ := by sorry
