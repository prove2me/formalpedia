-- Prove2me | Theorems.hex_4e.hex_bd.Thm_GlobalTheory_T_isDiamondMatrix_conj_mem_gamma1InterGamma0Level
-- name    : GlobalTheory.T.isDiamondMatrix_conj_mem_gamma1InterGamma0Level
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T16:12:09.75113+00:00
-- url     : https://prove2.me/theorems/4ebd0431-f44c-58a4-b35d-604a46365a2c
-- title:
--   T: is Diamond Matrix conj mem gamma1 Inter Gamma0 Level
-- statement:
--   The T construction uses the is Diamond Matrix conj mem gamma1 Inter Gamma0 Level property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsDiamondMatrixConjMemGamma1InterGamma0LevelStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsDiamondMatrixConjMemGamma1InterGamma0LevelStatement.lean#L7-L8

import Mathlib
import Definitions.hex_ca.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiamondMatrixConjMemGamma1InterGamma0Level
import Definitions.hex_a7.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetEqRelIndexMulPetProd
import Definitions.hex_bc.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiamondMatrixConjMemGamma1InterGamma0LevelStatement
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

theorem GlobalTheory.T.isDiamondMatrix_conj_mem_gamma1InterGamma0Level : ∀ (N l : ℕ) (d : ℤ) (σ γ : SL(2, ℤ)), GlobalTheory.Hk.IsDia N l d σ → γ ∈ GlobalTheory.Hk.lev N l → σ * γ * σ⁻¹ ∈ GlobalTheory.Hk.lev N l := by sorry
