-- Prove2me | Theorems.hex_6d.hex_4c.Thm_GlobalTheory_T_modularForm_gamma1InterGamma0_ext_qExpansionCoeff
-- name    : GlobalTheory.T.modularForm_gamma1InterGamma0_ext_qExpansionCoeff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T16:33:42.936376+00:00
-- url     : https://prove2.me/theorems/6d4cdcde-b589-57be-9d02-af6bd6d3e134
-- title:
--   T: modular Form gamma1 Inter Gamma0 ext q Expansion Coeff
-- statement:
--   The T construction uses the modular Form gamma1 Inter Gamma0 ext q Expansion Coeff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ModularFormGamma1InterGamma0ExtQExpansionCoeffStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ModularFormGamma1InterGamma0ExtQExpansionCoeffStatement.lean#L7-L8

import Mathlib
import Definitions.hex_64.hex_18.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularFormGamma1InterGamma0ExtQExpansionCoeff
import Definitions.hex_a7.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetEqRelIndexMulPetProd
import Definitions.hex_d0.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularFormGamma1InterGamma0ExtQExpansionCoeffStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperHalfPlane ModularForm CongruenceSubgroup MeasureTheory
open scoped MatrixGroups ModularForm Manifold
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.modularForm_gamma1InterGamma0_ext_qExpansionCoeff : ∀ (N l : ℕ) (k : ℤ), 0 < N → ∀ f g : ModularForm (GlobalTheory.Hk.lev N l) k, (∀ n, GlobalTheory.Hk.coef ⇑f n = GlobalTheory.Hk.coef ⇑g n) → f = g := by sorry
