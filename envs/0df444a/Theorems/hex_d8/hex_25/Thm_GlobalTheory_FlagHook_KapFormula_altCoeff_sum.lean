-- Prove2me | Theorems.hex_d8.hex_25.Thm_GlobalTheory_FlagHook_KapFormula_altCoeff_sum
-- name    : GlobalTheory.FlagHook.KapFormula.altCoeff_sum
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T10:51:22.55889+00:00
-- url     : https://prove2.me/theorems/d825012e-fc3a-42b7-966b-867eb88a74cb
-- title:
--   Kap Formula: alt Coeff sum
-- statement:
--   The Kap Formula construction uses the alt Coeff sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KappaFormulaHookSchur.lean#L13-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KappaFormulaHookSchur.lean#L13-L17

import Mathlib
import Definitions.hex_23.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AltCoeffRho
import Definitions.hex_ae.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlternatingCoefficientFormulaStatement
import Definitions.hex_f6.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagDegreeVandermondeStatement
import Definitions.hex_b2.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HookFunctionalPowerSumStatement
import Definitions.hex_71.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HookFunctionalPowerSumOtherStatement
import Definitions.hex_9d.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KappaFormulaHookSchur
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset GlobalTheory.FlagHook Formalism.DegreeFormula
open GlobalTheory GlobalTheory.FlagHook GlobalTheory.FlagHook.KapFormula

theorem GlobalTheory.FlagHook.KapFormula.altCoeff_sum {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ} (n : ι → Fin N → ℕ)
    {α : Type} (s : Finset α) (P : α → MvPolynomial (ι × Fin N) ℝ) :
    altCoeff n (∑ a ∈ s, P a) = ∑ a ∈ s, altCoeff n (P a) := by sorry
