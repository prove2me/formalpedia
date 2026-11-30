-- Prove2me | Theorems.hex_4a.hex_12.Thm_GlobalTheory_Hk_lev_le_conj
-- name    : GlobalTheory.Hk.lev_le_conj
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T16:06:48.450457+00:00
-- url     : https://prove2.me/theorems/4a12476c-16b0-5762-9508-a198ad7df187
-- title:
--   Hk: lev le conj
-- statement:
--   The Hk construction uses the lev le conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/DiamondOperatorOfMatrixModularFormGamma1InterGam.lean#L47-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/DiamondOperatorOfMatrixModularFormGamma1InterGam.lean#L47-L53

import Mathlib
import Definitions.hex_a7.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetEqRelIndexMulPetProd
import Definitions.hex_c9.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DiamondOperatorOfMatrixModularFormGamma1InterGam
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
open ConjAct Pointwise
open GlobalTheory GlobalTheory.Hk

theorem GlobalTheory.Hk.lev_le_conj {N l : ℕ} {d : ℤ} {σ : SL(2, ℤ)} (hσ : IsDia N l d σ) :
    (lev N l : Subgroup (GL (Fin 2) ℝ)) ≤
      toConjAct (Matrix.SpecialLinearGroup.mapGL ℝ σ)⁻¹ • (lev N l : Subgroup (GL (Fin 2) ℝ)) := by sorry
