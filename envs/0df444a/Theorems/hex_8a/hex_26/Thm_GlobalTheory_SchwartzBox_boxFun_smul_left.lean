-- Prove2me | Theorems.hex_8a.hex_26.Thm_GlobalTheory_SchwartzBox_boxFun_smul_left
-- name    : GlobalTheory.SchwartzBox.boxFun_smul_left
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T10:14:56.610261+00:00
-- url     : https://prove2.me/theorems/8a264a81-c4ee-5e03-83cf-565e8c90d0a3
-- title:
--   Schwartz Box: box Fun smul left
-- statement:
--   The Schwartz Box construction uses the box Fun smul left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProductFunctionOnSumCoordsMemAdelicSchwartzSpace.lean#L110-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProductFunctionOnSumCoordsMemAdelicSchwartzSpace.lean#L110-L112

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

theorem GlobalTheory.SchwartzBox.boxFun_smul_left {R κ κ' : Type} (c : ℂ) (a : (κ → R) → ℂ) (φ : (κ' → R) → ℂ) :
    boxFun (c • a) φ = c • boxFun a φ := by sorry
