-- Prove2me | Theorems.hex_a9.hex_e7.Thm_P2M_GlobalTheory_EtC_AWChain_d__zero_ed8d4e49a44e
-- name    : P2M_GlobalTheory_EtC_AWChain_d__zero_ed8d4e49a44e
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:56:57.706541+00:00
-- url     : https://prove2.me/theorems/a9e7bef8-de6f-5791-ae69-12f31c7206c7
-- title:
--   P2 M Global Theory Et C AWChain d  zero ed8d4e49a44e: P2 M Global Theory Et C AWChain d  zero ed8d4e49a44e
-- statement:
--   The P2 M Global Theory Et C AWChain d  zero ed8d4e49a44e construction uses the P2 M Global Theory Et C AWChain d  zero ed8d4e49a44e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlexanderWhitneyDiagonalAndSwapChainMaps.lean#L84-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlexanderWhitneyDiagonalAndSwapChainMaps.lean#L84-L85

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

theorem P2M_GlobalTheory_EtC_AWChain_d__zero_ed8d4e49a44e {N r : ℕ} (a : SimplexCategory.mk 0 ⟶ SimplexCategory.mk N) (b : SimplexCategory.mk r ⟶ SimplexCategory.mk N) :
    Pr.d₁ (⟨0, r, a, b⟩ : Pr N) = 0 := by sorry

alias «GlobalTheory».«EtC».«AWChain».«d₁_zero» := P2M_GlobalTheory_EtC_AWChain_d__zero_ed8d4e49a44e
