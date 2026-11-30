-- Prove2me | Theorems.hex_b9.hex_2f.Thm_GlobalTheory_TensorFactorUnique_exists_contr_ne_zero
-- name    : GlobalTheory.TensorFactorUnique.exists_contr_ne_zero
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T02:55:15.696963+00:00
-- url     : https://prove2.me/theorems/b92fa3ae-89c9-54b1-87cf-3cc10b094839
-- title:
--   Tensor Factor Unique: exists contr ne zero
-- statement:
--   The Tensor Factor Unique construction uses the exists contr ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/TensorProductDeterminesFactorClasses.lean#L25-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/TensorProductDeterminesFactorClasses.lean#L25-L41

import Mathlib
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_e2.hex_de.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SmRep
import Definitions.hex_18.hex_93.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ContractMultilinearApply
import Definitions.hex_c3.hex_40.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TensorProductDeterminesFactorClasses
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.TensorFactorUnique
open GlobalTheory.SmGL
variable {β : Type} [Fintype β] [DecidableEq β] {X : β → Type} [∀ a, AddCommGroup (X a)]
  [∀ a, Module ℂ (X a)]

theorem GlobalTheory.TensorFactorUnique.exists_contr_ne_zero (j : β) {y : PiTensorProduct ℂ X} (hy : y ≠ 0) :
    ∃ l : ∀ a, X a →ₗ[ℂ] ℂ, contr l j y ≠ 0 := by sorry
