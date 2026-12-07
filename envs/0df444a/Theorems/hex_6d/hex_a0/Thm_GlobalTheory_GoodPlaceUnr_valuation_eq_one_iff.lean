-- Prove2me | Theorems.hex_6d.hex_a0.Thm_GlobalTheory_GoodPlaceUnr_valuation_eq_one_iff
-- name    : GlobalTheory.GoodPlaceUnr.valuation_eq_one_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:03:00.893486+00:00
-- url     : https://prove2.me/theorems/6da0dc49-0a7a-5db0-9fd0-83aeb95a25fa
-- title:
--   Good Place Unr: valuation eq one iff
-- statement:
--   The Good Place Unr construction uses the valuation eq one iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnramifiedLocalCharactersGood.lean#L14-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnramifiedLocalCharactersGood.lean#L14-L20

import Mathlib
import Definitions.hex_1e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMidJacAt
import Definitions.hex_8f.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDetProdConstAt
import Definitions.hex_7e.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WittRankLeSignatureSum
import Definitions.hex_64.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramifiedLocalCharactersGood
import Theorems.hex_f4.hex_57.Thm_GlobalTheory_LocGL_valuation_eq_one_iff
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability GlobalTheory.ThK.DetProd
open scoped TensorProduct
open GlobalTheory GlobalTheory.GoodPlaceUnr
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField

theorem GlobalTheory.GoodPlaceUnr.valuation_eq_one_iff {E : Type} [Field E] [NumberField E] (w : HeightOneSpectrum (𝓞 E))
    (x : w.adicCompletion E) :
    ValuativeRel.valuation (w.adicCompletion E) x = 1 ↔ Valued.v x = 1 := by sorry
