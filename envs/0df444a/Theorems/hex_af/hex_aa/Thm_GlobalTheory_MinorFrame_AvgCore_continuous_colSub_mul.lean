-- Prove2me | Theorems.hex_af.hex_aa.Thm_GlobalTheory_MinorFrame_AvgCore_continuous_colSub_mul
-- name    : GlobalTheory.MinorFrame.AvgCore.continuous_colSub_mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T04:20:02.430479+00:00
-- url     : https://prove2.me/theorems/afaa4eec-acdd-57b0-a0d4-870744786abc
-- title:
--   Avg Core: continuous col Sub mul
-- statement:
--   The Avg Core construction uses the continuous col Sub mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/AverageDetCharMonomialEqSumProdMinors.lean#L16-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/AverageDetCharMonomialEqSumProdMinors.lean#L16-L44

import Mathlib
import Definitions.hex_a7.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProdMinorsMemInv
import Definitions.hex_3a.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockDetCharInvariantsLeSpanProdMaximalMinorsStatement
import Definitions.hex_b8.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryAverageKillsFockComplementRelInvariantsStatement
import Definitions.hex_87.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralDetCharacterFockColumnSubstitutionEqZeroStatement
import Definitions.hex_81.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsRationalFockProjectionMaximalMinorsStatement
import Definitions.hex_19.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AverageDetCharMonomialEqSumProdMinors
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical MeasureTheory MvPolynomial
open GlobalTheory GlobalTheory.MinorFrame GlobalTheory.MinorFrame.AvgCore
variable {ι : Type} [Fintype ι] {a d : ℕ}

theorem GlobalTheory.MinorFrame.AvgCore.continuous_colSub_mul (Λ : Pol ι d a →ₗ[ℂ] ℂ) (P : Pol ι d a) : ∀ Q : Pol ι d a,
    Continuous (fun G : ι → Fin a → Fin a → ℂ => Λ (colSub (fun τ => Matrix.of (G τ)) P * Q)) := by sorry
