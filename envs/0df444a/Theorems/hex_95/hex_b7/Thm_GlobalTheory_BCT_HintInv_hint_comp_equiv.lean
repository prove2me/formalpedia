-- Prove2me | Theorems.hex_95.hex_b7.Thm_GlobalTheory_BCT_HintInv_hint_comp_equiv
-- name    : GlobalTheory.BCT.HintInv.hint_comp_equiv
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T20:15:32.980685+00:00
-- url     : https://prove2.me/theorems/95b7889b-2d46-5d40-b8ee-38fc17263398
-- title:
--   Hint Inv: hint comp equiv
-- statement:
--   The Hint Inv construction uses the hint comp equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HaarIntegralNormalizedIntegralMatricesTwoSidedMu.lean#L20-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HaarIntegralNormalizedIntegralMatricesTwoSidedMu.lean#L20-L44

import Definitions.hex_83.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DgMatOne
import Definitions.hex_92.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarIntegralNormalizedIntegralMatricesTwoSidedMu
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT GlobalTheory.BCT.CtLevel
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.BCT GlobalTheory.BCT.HintInv

theorem GlobalTheory.BCT.HintInv.hint_comp_equiv {H : Type} [Group H] (K : Subgroup H) (φ : H ≃* H) (hK : K.map (φ : H →* H) = K)
    (u : H → ℂ) : hint K (u ∘ φ) = hint K u := by sorry
