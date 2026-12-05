-- Prove2me | Theorems.hex_9c.hex_7f.Thm_GlobalTheory_KFixIrr_EvenStepTens_witness
-- name    : GlobalTheory.KFixIrr.EvenStepTens.witness
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T03:09:56.66049+00:00
-- url     : https://prove2.me/theorems/9c7fdca5-8b89-5506-b772-84936ffb6570
-- title:
--   Even Step Tens: witness
-- statement:
--   The Even Step Tens construction uses the witness property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KFixedDegreeFiltrationStepUp.lean#L160-L184
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KFixedDegreeFiltrationStepUp.lean#L160-L184

import Mathlib
import Definitions.hex_8f.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TprodMemDegLE
import Definitions.hex_a6.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterPartTensorSpan
import Definitions.hex_c8.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockActionHomogeneousEigenvectorStatement
import Definitions.hex_3f.hex_69.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LineMatrixKroneckerLeftFactorEqZeroOfIsPC
import Definitions.hex_51.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KFixedDegreeFiltrationStepUp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open Formalism.BasicNotions.TH GlobalTheory.RealLift MvPolynomial
open GlobalTheory GlobalTheory.KFixIrr GlobalTheory.KFixIrr.EvenStepTens
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P Q R S : ℕ}

theorem GlobalTheory.KFixIrr.EvenStepTens.witness (c : ι → ℚ) (m : ℕ) (T₀ : ⨂[ℂ] _ : ι, Formalism.BasicNotions.TH.Pol P Q R S) (h0 : T₀ ≠ 0)
    (hT₀ : T₀ ∈ chiPart ι P Q R S c ⊓ degLE ι P Q R S m) :
    ∃ d : ι → ℕ, ∑ w, d w ≤ m ∧ ∃ g₀ : ι → Formalism.BasicNotions.TH.Pol P Q R S,
      ∀ w, g₀ w ≠ 0 ∧ g₀ w ∈ homog (Ln P Q R S) (d w) ∧ g₀ w ∈ chiOne P Q R S (c w) := by sorry
