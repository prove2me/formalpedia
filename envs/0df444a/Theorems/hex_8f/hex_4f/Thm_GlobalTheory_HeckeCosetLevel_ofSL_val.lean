-- Prove2me | Theorems.hex_8f.hex_4f.Thm_GlobalTheory_HeckeCosetLevel_ofSL_val
-- name    : GlobalTheory.HeckeCosetLevel.ofSL_val
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T11:39:17.131808+00:00
-- url     : https://prove2.me/theorems/8f4f7f31-7df6-414a-9e63-eae55ee18e7c
-- title:
--   Hecke Coset Level: of SL val
-- statement:
--   The Hecke Coset Level construction uses the of SL val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HeckeProductInvariant.lean#L12-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HeckeProductInvariant.lean#L12-L14

import Mathlib
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_ef.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeProductInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ
open GlobalTheory GlobalTheory.HeckeCosetLevel

theorem GlobalTheory.HeckeCosetLevel.ofSL_val (γ : SL(2, ℤ)) :
    (((ofSL γ : GQ) : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) = (γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℚ) := by sorry
