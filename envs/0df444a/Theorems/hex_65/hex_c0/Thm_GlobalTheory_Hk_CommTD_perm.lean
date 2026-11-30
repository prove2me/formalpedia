-- Prove2me | Theorems.hex_65.hex_c0.Thm_GlobalTheory_Hk_CommTD_perm
-- name    : GlobalTheory.Hk.CommTD.perm
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T16:08:12.620224+00:00
-- url     : https://prove2.me/theorems/65c09cda-b932-598d-a6d0-f5d3992572dd
-- title:
--   Comm TD: perm
-- statement:
--   The Comm TD construction uses the perm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HeckeOperatorCommutesDiamond.lean#L162-L187
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HeckeOperatorCommutesDiamond.lean#L162-L187

import Mathlib
import Definitions.hex_a7.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetEqRelIndexMulPetProd
import Definitions.hex_39.hex_95.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsMulOfDetZero
import Definitions.hex_54.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeOperatorCommutesDiamond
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
noncomputable section
open GlobalTheory GlobalTheory.Hk GlobalTheory.Hk.CommTD

theorem GlobalTheory.Hk.CommTD.perm {N l q : ℕ} (hq : q.Prime) (hqN : ¬ q ∣ N * l) {w : SL(2, ℤ)} (hw : IsDia N l q w)
    (ρ : SL(2, ℤ)) (hρ : ((ρ 1 0 : ℤ) : ZMod (N * l)) = 0) :
    ∃ (s : Option (Fin q) → Option (Fin q)) (δ : Option (Fin q) → SL(2, ℤ)), Function.Bijective s ∧
      ∀ x, δ x ∈ lev N l ∧ ρ.1 * rep q w x = (δ x).1 * rep q w (s x) * ρ.1 := by sorry
