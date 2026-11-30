-- Prove2me | Theorems.hex_bd.hex_77.Thm_GlobalTheory_EtC_AWChain_aw_wa_chain
-- name    : GlobalTheory.EtC.AWChain.aw_wa_chain
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:56:46.715738+00:00
-- url     : https://prove2.me/theorems/bd778295-255c-58d2-a5b2-01226178fd76
-- title:
--   AWChain: aw wa chain
-- statement:
--   The AWChain construction uses the aw wa chain property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlexanderWhitneyDiagonalAndSwapChainMaps.lean#L146-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlexanderWhitneyDiagonalAndSwapChainMaps.lean#L146-L148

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

theorem GlobalTheory.EtC.AWChain.aw_wa_chain : ∀ N, Pr.d (N + 1) (Pr.aw (N + 1)) = Pr.bd (Pr.aw N) ∧
    Pr.d (N + 1) (Pr.wa (N + 1)) = Pr.bd (Pr.wa N) := by sorry
