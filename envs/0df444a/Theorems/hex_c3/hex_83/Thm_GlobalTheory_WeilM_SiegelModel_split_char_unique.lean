-- Prove2me | Theorems.hex_c3.hex_83.Thm_GlobalTheory_WeilM_SiegelModel_split_char_unique
-- name    : GlobalTheory.WeilM.SiegelModel.split_char_unique
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T08:10:43.497283+00:00
-- url     : https://prove2.me/theorems/c383de3a-6400-58c0-b378-ea2c291ed54d
-- title:
--   Siegel Model: split char unique
-- statement:
--   The Siegel Model construction uses the split char unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/AdelicAdmissibleSmul.lean#L782-L790
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/AdelicAdmissibleSmul.lean#L782-L790

import Mathlib
import Definitions.hex_b9.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HilbertNinetyQuotientHomEqIff
import Definitions.hex_4e.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLocallyConstantSplitOm
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_cc.hex_9a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AdelicAdmissibleSmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix ValuativeRel NumberField
open scoped NNReal Topology
open GlobalTheory GlobalTheory.WeilM GlobalTheory.WeilM.SiegelModel

theorem GlobalTheory.WeilM.SiegelModel.split_char_unique {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [Invertible (2 : F)] {α κ : Type} [Fintype α] [DecidableEq α] [Fintype κ] (ψ : AddChar F ℂ) (hψ : Continuous ψ)
    (hψ1 : ψ ≠ 1) {JA : Matrix α α (F × F)} {JB : Matrix Unit Unit (F × F)} (hA : IsHerm (swapA F) JA)
    (hB : IsHerm (swapA F) JB) (σ : κ ≃ α × Unit) (χ χ' : (F × F)ˣ →* Circle) (hc : Continuous χ)
    (hχ : ResEtaPow (⊥ : Subgroup Fˣ) χ (Fintype.card α)) :
    IsUWeilSplit (swapA F) (sbClass F) ψ (1, -1) JA (dbl JB) (splitDarboux hA hB.dbl (dblNum σ)) χ' (diagCols Unit)
      (splitOm (distribHaarChar F) χ (dbl JB) (dblNum σ)) ↔ χ' = χ := by sorry
