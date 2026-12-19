-- Prove2me | Theorems.hex_83.hex_c4.Thm_P2M_GlobalTheory_KZ_DiamU_isDiam_sgD_of_coprime__26a760cfedc4
-- name    : P2M_GlobalTheory_KZ_DiamU_isDiam_sgD_of_coprime__26a760cfedc4
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T13:41:07.127093+00:00
-- url     : https://prove2.me/theorems/83c407dc-881f-5164-be32-47aee129a6d4
-- title:
--   P2 M Global Theory KZ Diam U is Diam sg D of coprime  26a760cfedc4: P2 M Global Theory KZ Diam U is Diam sg D of coprime  26a760cfedc4
-- statement:
--   The P2 M Global Theory KZ Diam U is Diam sg D of coprime  26a760cfedc4 construction uses the P2 M Global Theory KZ Diam U is Diam sg D of coprime  26a760cfedc4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/DiamondCommutesHeckeU.lean#L14-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/DiamondCommutesHeckeU.lean#L14-L19

import Mathlib
import Definitions.hex_6c.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsRootOfIsAlgClosed
import Definitions.hex_ea.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EeProd
import Definitions.hex_33.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_OpLDOneSubMemTriv
import Definitions.hex_68.hex_56.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SlMulToRingEquiv
import Definitions.hex_3c.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsCuspFunctionalValueModPrimePowDiamondIndepende
import Definitions.hex_bc.hex_76.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DiamondCommutesHeckeU
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.KZ GlobalTheory.CyclotomicQExpansion GlobalTheory.Glue
open scoped MatrixGroups
noncomputable section
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.DiamU

theorem P2M_GlobalTheory_KZ_DiamU_isDiam_sgD_of_coprime__26a760cfedc4 {N l d : ℕ} (hl : l ≠ 0) (hd : Nat.Coprime d N) : IsDiam N l d (sgD N l d) := by sorry

alias «GlobalTheory».«KZ».«DiamU».«isDiam_sgD_of_coprime'» := P2M_GlobalTheory_KZ_DiamU_isDiam_sgD_of_coprime__26a760cfedc4
