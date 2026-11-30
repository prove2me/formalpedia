-- Prove2me | Theorems.hex_c5.hex_9f.Thm_GlobalTheory_HeckeCosetLevel_toGQ_SL
-- name    : GlobalTheory.HeckeCosetLevel.toGQ_SL
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:40:15.716884+00:00
-- url     : https://prove2.me/theorems/c59fc2f5-e089-56c0-84c7-3a7c5d419d5a
-- title:
--   Hecke Coset Level: to GQ SL
-- statement:
--   The Hecke Coset Level construction uses the to GQ SL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HeckeProductInvariant.lean#L24-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HeckeProductInvariant.lean#L24-L26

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

theorem GlobalTheory.HeckeCosetLevel.toGQ_SL (γ : SL(2, ℤ)) : toGQ (γ : Matrix (Fin 2) (Fin 2) ℤ) = ofSL γ := by sorry
