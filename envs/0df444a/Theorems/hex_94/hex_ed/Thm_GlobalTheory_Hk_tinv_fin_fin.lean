-- Prove2me | Theorems.hex_94.hex_ed.Thm_GlobalTheory_Hk_tinv_fin_fin
-- name    : GlobalTheory.Hk.tinv_fin_fin
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T16:10:18.202279+00:00
-- url     : https://prove2.me/theorems/94ed53cf-7723-5d2f-bbb4-e84486d22395
-- title:
--   Hk: tinv fin fin
-- statement:
--   The Hk construction uses the tinv fin fin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/UpperTriangularMulEqMulUpperTriangularGamma1Inte.lean#L10-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/UpperTriangularMulEqMulUpperTriangularGamma1Inte.lean#L10-L65

import Mathlib
import Definitions.hex_a7.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetEqRelIndexMulPetProd
import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_8b.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UpperTriangularMulEqMulUpperTriangularGamma1Inte
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped MatrixGroups ModularForm
open GlobalTheory.HeckeFamilyMatrices
open GlobalTheory GlobalTheory.Hk

theorem GlobalTheory.Hk.tinv_fin_fin : ∀ (N l q j : ℕ) (γ : SL(2, ℤ)), q.Prime → ¬ q ∣ N * l → j < q → γ ∈ GlobalTheory.Hk.lev N l →
    ¬ (q : ℤ) ∣ mat γ 0 0 + j * mat γ 1 0 → ∃ j' < q, ∃ γ' ∈ GlobalTheory.Hk.lev N l,
      !![(1 : ℤ), (j : ℤ); 0, (q : ℤ)] * mat γ = mat γ' * !![(1 : ℤ), (j' : ℤ); 0, (q : ℤ)] := by sorry
