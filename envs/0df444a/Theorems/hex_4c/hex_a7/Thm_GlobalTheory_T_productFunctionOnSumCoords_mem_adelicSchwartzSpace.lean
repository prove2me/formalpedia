-- Prove2me | Theorems.hex_4c.hex_a7.Thm_GlobalTheory_T_productFunctionOnSumCoords_mem_adelicSchwartzSpace
-- name    : GlobalTheory.T.productFunctionOnSumCoords_mem_adelicSchwartzSpace
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T10:23:59.548262+00:00
-- url     : https://prove2.me/theorems/4ca7c92c-b8ac-5a09-a9e5-e4ab284ea5f5
-- title:
--   T: product Function On Sum Coords mem adelic Schwartz Space
-- statement:
--   The T construction uses the product Function On Sum Coords mem adelic Schwartz Space property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProductFunctionOnSumCoordsMemAdelicSchwartzSpaceStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProductFunctionOnSumCoordsMemAdelicSchwartzSpaceStatement.lean#L7-L8

import Mathlib
import Definitions.hex_42.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductFunctionOnSumCoordsMemAdelicSchwartzSpace
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_35.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductFunctionOnSumCoordsMemAdelicSchwartzSpaceStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.productFunctionOnSumCoords_mem_adelicSchwartzSpace : ∀ (F : Type) [Field F] [NumberField F] (κ κ' : Type) [Fintype κ] [Fintype κ'], ∀ φ₁ ∈ schA F κ, ∀ φ₂ ∈ schA F κ', boxFun φ₁ φ₂ ∈ schA F (κ ⊕ κ') := by sorry
