-- Prove2me | Theorems.hex_84.hex_10.Thm_GlobalTheory_Hk_isDia_mul_of_isDia
-- name    : GlobalTheory.Hk.isDia_mul_of_isDia
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T17:08:38.642181+00:00
-- url     : https://prove2.me/theorems/8410ee9d-c603-504d-8e8f-4b8dc40ab6eb
-- title:
--   Hk: is Dia mul of is Dia
-- statement:
--   The Hk construction uses the is Dia mul of is Dia property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HeckeTCoeffFormulaCommDistinctPrimes.lean#L15-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HeckeTCoeffFormulaCommDistinctPrimes.lean#L15-L28

import Mathlib
import Definitions.hex_a7.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetEqRelIndexMulPetProd
import Definitions.hex_d0.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularFormGamma1InterGamma0ExtQExpansionCoeffStatement
import Definitions.hex_8a.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeOperatorCommutesDiamondStatement
import Definitions.hex_5e.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DiamondOperatorOfMatrixCongrStatement
import Definitions.hex_75.hex_41.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DiamondOperatorOfMatrixModularFormGamma1InterGamStatement
import Definitions.hex_7d.hex_49.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DiamondOperatorOfMatrixCompMulStatement
import Definitions.hex_20.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_QExpansionCoeffHeckeTOperatorGamma1InterGamma0Statement
import Definitions.hex_56.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeTOperatorExplicitModularFormStatement
import Definitions.hex_e2.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeTCoeffFormulaCommDistinctPrimes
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
open GlobalTheory GlobalTheory.Hk

theorem GlobalTheory.Hk.isDia_mul_of_isDia {N l : ℕ} {d e : ℤ} {σ τ : SL(2, ℤ)} (hσ : IsDia N l d σ)
    (hτ : IsDia N l e τ) : IsDia N l (d * e) (σ * τ) := by sorry
