-- Prove2me | Theorems.hex_81.hex_14.Thm_P2M_GlobalTheory_K5_QRoot_eval__sum_eq_c7357ad5a4c0
-- name    : P2M_GlobalTheory_K5_QRoot_eval__sum_eq_c7357ad5a4c0
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:45:45.797508+00:00
-- url     : https://prove2.me/theorems/8114acc1-9103-567e-861f-8ecc9e0f07e4
-- title:
--   P2 M Global Theory K5 QRoot eval  sum eq c7357ad5a4c0: P2 M Global Theory K5 QRoot eval  sum eq c7357ad5a4c0
-- statement:
--   The P2 M Global Theory K5 QRoot eval  sum eq c7357ad5a4c0 construction uses the P2 M Global Theory K5 QRoot eval  sum eq c7357ad5a4c0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsReparametrizationByTowerParameter.lean#L181-L187
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsReparametrizationByTowerParameter.lean#L181-L187

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_28.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsReparametrizationByTowerParameter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial
open GlobalTheory GlobalTheory.K5 GlobalTheory.K5.QRoot
variable (p : ℕ) [hp : Fact p.Prime] (n : ℕ)

theorem P2M_GlobalTheory_K5_QRoot_eval__sum_eq_c7357ad5a4c0 (c : ℕ → O0 p) (k : ℕ) (y : ℕ → Lau p)
    (hy : ∀ j, AdicCompletion.evalₐ (pI p) k (c j) = Ideal.Quotient.mk _ (y j)) :
    AdicCompletion.evalₐ (pI p) k (∑ j ∈ Finset.range (p ^ n), vO p n (c j) * qO p ^ j) =
      Ideal.Quotient.mk _ (∑ j ∈ Finset.range (p ^ n), vL p n (y j) * HahnSeries.single (j : ℤ) (1 : ℤ_[p])) := by sorry

alias «GlobalTheory».«K5».«QRoot».«evalₐ_sum_eq» := P2M_GlobalTheory_K5_QRoot_eval__sum_eq_c7357ad5a4c0
