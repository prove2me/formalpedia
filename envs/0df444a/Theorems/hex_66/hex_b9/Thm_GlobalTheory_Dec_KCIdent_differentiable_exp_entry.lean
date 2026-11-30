-- Prove2me | Theorems.hex_66.hex_b9.Thm_GlobalTheory_Dec_KCIdent_differentiable_exp_entry
-- name    : GlobalTheory.Dec.KCIdent.differentiable_exp_entry
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T22:43:24.773882+00:00
-- url     : https://prove2.me/theorems/66b94d2c-10a7-5eda-ba52-75108cefc832
-- title:
--   KCIdent: differentiable exp entry
-- statement:
--   The KCIdent construction uses the differentiable exp entry property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/EqZeroOnKCOfEqZeroOnKset.lean#L20-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/EqZeroOnKCOfEqZeroOnKset.lean#L20-L27

import Mathlib
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_6a.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EqZeroOnKCOfEqZeroOnKset
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Dec
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.Dec GlobalTheory.Dec.KCIdent

theorem GlobalTheory.Dec.KCIdent.differentiable_exp_entry {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    Differentiable ℂ (fun z : ℂ => NormedSpace.exp (z • X) i j) := by sorry
