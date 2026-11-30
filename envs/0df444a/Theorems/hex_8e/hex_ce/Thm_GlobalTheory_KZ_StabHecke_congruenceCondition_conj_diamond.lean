-- Prove2me | Theorems.hex_8e.hex_ce.Thm_GlobalTheory_KZ_StabHecke_congruenceCondition_conj_diamond
-- name    : GlobalTheory.KZ.StabHecke.congruenceCondition_conj_diamond
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T17:18:24.241303+00:00
-- url     : https://prove2.me/theorems/8ece1181-7306-5cef-9611-b98bb1853cf5
-- title:
--   Stab Hecke: congruence Condition conj diamond
-- statement:
--   The Stab Hecke construction uses the congruence Condition conj diamond property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HeckeStableCongruenceConjDiamondMatrix.lean#L9-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HeckeStableCongruenceConjDiamondMatrix.lean#L9-L37

import Mathlib
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_e8.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeLetterPreservesBasisSet
import Definitions.hex_d3.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeStableCongruenceConjDiamondMatrix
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
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.StabHecke

theorem GlobalTheory.KZ.StabHecke.congruenceCondition_conj_diamond : ∀ (N l d : ℕ) (σ : SL(2, ℤ)) (r : Matrix (Fin 2) (Fin 2) ℤ), IsDiam N l d σ → PP N l r →
    PP N l ((σ : Matrix (Fin 2) (Fin 2) ℤ) * r * ((σ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)) := by sorry
