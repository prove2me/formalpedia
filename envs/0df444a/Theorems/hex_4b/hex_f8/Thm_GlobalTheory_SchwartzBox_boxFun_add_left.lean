-- Prove2me | Theorems.hex_4b.hex_f8.Thm_GlobalTheory_SchwartzBox_boxFun_add_left
-- name    : GlobalTheory.SchwartzBox.boxFun_add_left
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T10:15:49.175928+00:00
-- url     : https://prove2.me/theorems/4bf8ae17-ee2b-58bb-a12c-61635ee4a8e1
-- title:
--   Schwartz Box: box Fun add left
-- statement:
--   The Schwartz Box construction uses the box Fun add left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProductFunctionOnSumCoordsMemAdelicSchwartzSpace.lean#L106-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProductFunctionOnSumCoordsMemAdelicSchwartzSpace.lean#L106-L108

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

theorem GlobalTheory.SchwartzBox.boxFun_add_left {R κ κ' : Type} (a b : (κ → R) → ℂ) (φ : (κ' → R) → ℂ) :
    boxFun (a + b) φ = boxFun a φ + boxFun b φ := by sorry
