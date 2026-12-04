-- Prove2me | Theorems.hex_72.hex_03.Thm_GlobalTheory_SchwartzBox_boxFun_smul_right
-- name    : GlobalTheory.SchwartzBox.boxFun_smul_right
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T10:15:05.175889+00:00
-- url     : https://prove2.me/theorems/7203f4f6-faae-5161-8c26-5da0d27001a7
-- title:
--   Schwartz Box: box Fun smul right
-- statement:
--   The Schwartz Box construction uses the box Fun smul right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProductFunctionOnSumCoordsMemAdelicSchwartzSpace.lean#L121-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProductFunctionOnSumCoordsMemAdelicSchwartzSpace.lean#L121-L123

import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_42.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductFunctionOnSumCoordsMemAdelicSchwartzSpace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open scoped Matrix TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.SchwartzBox

theorem GlobalTheory.SchwartzBox.boxFun_smul_right {R κ κ' : Type} (c : ℂ) (φ : (κ → R) → ℂ) (a : (κ' → R) → ℂ) :
    boxFun φ (c • a) = c • boxFun φ a := by sorry
