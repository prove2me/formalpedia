-- Prove2me | Theorems.hex_b5.hex_b1.Thm_GlobalTheory_KZ_isDiam_mul_comm_mod_Gam
-- name    : GlobalTheory.KZ.isDiam_mul_comm_mod_Gam
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T17:18:10.991308+00:00
-- url     : https://prove2.me/theorems/b5b10263-c039-59b0-a5cf-09402a9e2043
-- title:
--   KZ: is Diam mul comm mod Gam
-- statement:
--   The KZ construction uses the is Diam mul comm mod Gam property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/DiamondMatrixMulCommModGamma1CapGamma0.lean#L9-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/DiamondMatrixMulCommModGamma1CapGamma0.lean#L9-L22

import Mathlib
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_e8.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeLetterPreservesBasisSet
import Definitions.hex_fd.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DiamondMatrixMulCommModGamma1CapGamma0
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ GlobalTheory.KZ.StabHecke
open GlobalTheory GlobalTheory.KZ

theorem GlobalTheory.KZ.isDiam_mul_comm_mod_Gam (N l d d' : ℕ) (σ σ' : SL(2, ℤ)) (h : IsDiam N l d σ) (h' : IsDiam N l d' σ') :
    ∃ g : SL(2, ℤ), g ∈ Gam N l ∧ σ' * σ = g * (σ * σ') := by sorry
