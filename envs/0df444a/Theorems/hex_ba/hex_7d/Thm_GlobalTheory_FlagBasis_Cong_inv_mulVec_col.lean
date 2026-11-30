-- Prove2me | Theorems.hex_ba.hex_7d.Thm_GlobalTheory_FlagBasis_Cong_inv_mulVec_col
-- name    : GlobalTheory.FlagBasis.Cong.inv_mulVec_col
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T23:28:04.64006+00:00
-- url     : https://prove2.me/theorems/ba7da856-6a1f-433c-8fff-b95c11289d30
-- title:
--   Cong: inv mul Vec col
-- statement:
--   The Cong construction uses the inv mul Vec col property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/LevelCongruenceIffFlagConditions.lean#L15-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/LevelCongruenceIffFlagConditions.lean#L15-L19

import Mathlib
import Definitions.hex_3b.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlagLevelCharacterEqPsiDivN
import Definitions.hex_30.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LevelCongruenceIffFlagConditions
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.DIV GlobalTheory.FlagBasis
open scoped TensorProduct
open GlobalTheory GlobalTheory.FlagBasis GlobalTheory.FlagBasis.Cong
variable {A : Type} [CommRing A] {S : Subring A} {n : ℕ} {g : A}

theorem GlobalTheory.FlagBasis.Cong.inv_mulVec_col (B C : Matrix (Fin n) (Fin n) A) (hCB : C * B = 1) (u : A) (j i : Fin n) :
    (C *ᵥ (u • fun l => B l j)) i = if i = j then u else 0 := by sorry
