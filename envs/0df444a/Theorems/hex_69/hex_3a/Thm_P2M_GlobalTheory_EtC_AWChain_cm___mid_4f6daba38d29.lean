-- Prove2me | Theorems.hex_69.hex_3a.Thm_P2M_GlobalTheory_EtC_AWChain_cm___mid_4f6daba38d29
-- name    : P2M_GlobalTheory_EtC_AWChain_cm___mid_4f6daba38d29
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:56:58.088479+00:00
-- url     : https://prove2.me/theorems/693a91a4-0158-53cc-851b-af7c7d8a6d56
-- title:
--   P2 M Global Theory Et C AWChain cm   mid 4f6daba38d29: P2 M Global Theory Et C AWChain cm   mid 4f6daba38d29
-- statement:
--   The P2 M Global Theory Et C AWChain cm   mid 4f6daba38d29 construction uses the P2 M Global Theory Et C AWChain cm   mid 4f6daba38d29 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlexanderWhitneyDiagonalAndSwapChainMaps.lean#L33-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlexanderWhitneyDiagonalAndSwapChainMaps.lean#L33-L38

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_40.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FaceSubMid
import Definitions.hex_f7.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlexanderWhitneyDiagonalAndSwapChainMaps
import Theorems.hex_21.hex_1f.Thm_GlobalTheory_EtC_CupSpec_hom_ext_val
import Theorems.hex_d0.hex_4e.Thm_GlobalTheory_EtC_CupSpec_sub_val
import Theorems.hex_45.hex_e5.Thm_P2M_GlobalTheory_EtC_CupSpec___sub_val_f5b62b5d9d11
import Theorems.hex_7c.hex_7b.Thm_P2M_GlobalTheory_EtC_CupSpec_sub___val_e555091f7cc0

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.AWChain
open GlobalTheory.EtC.CupSpec (sub_δ_val δ_sub_val sub_val hom_ext_val)
variable {N : ℕ}

theorem P2M_GlobalTheory_EtC_AWChain_cm___mid_4f6daba38d29 (j l : ℕ) (h : j + l ≤ N) (i : Fin (N + 2)) (i' : Fin (l + 2)) (hi : (i : ℕ) = j + i') :
    cm N j l ≫ SimplexCategory.δ i = SimplexCategory.δ i' ≫ cm (N + 1) j (l + 1) := by sorry

alias «GlobalTheory».«EtC».«AWChain».«cm_δ_mid» := P2M_GlobalTheory_EtC_AWChain_cm___mid_4f6daba38d29
