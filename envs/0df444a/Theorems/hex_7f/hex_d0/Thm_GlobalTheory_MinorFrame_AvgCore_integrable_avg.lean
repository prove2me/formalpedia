-- Prove2me | Theorems.hex_7f.hex_d0.Thm_GlobalTheory_MinorFrame_AvgCore_integrable_avg
-- name    : GlobalTheory.MinorFrame.AvgCore.integrable_avg
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T04:19:49.498563+00:00
-- url     : https://prove2.me/theorems/7fd0842e-012b-5b56-8487-97ff7e7908e3
-- title:
--   Avg Core: integrable avg
-- statement:
--   The Avg Core construction uses the integrable avg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/AverageDetCharMonomialEqSumProdMinors.lean#L49-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/AverageDetCharMonomialEqSumProdMinors.lean#L49-L78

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

theorem GlobalTheory.MinorFrame.AvgCore.integrable_avg {K : Type} [Group K] [MeasurableSpace K] (ν : Measure K) [IsFiniteMeasure ν]
    (ρ : K →* (ι → Matrix.unitaryGroup (Fin a) ℂ))
    (hmeas : ∀ τ i j, Measurable fun g => (ρ g τ : Matrix (Fin a) (Fin a) ℂ) i j) (z : ι → ℤ)
    (Λ : Pol ι d a →ₗ[ℂ] ℂ) (P : Pol ι d a) :
    Integrable (fun g => (∏ τ, (ρ g τ : Matrix (Fin a) (Fin a) ℂ).det ^ (z τ)) *
      Λ (colSub (fun τ => (ρ g τ : Matrix (Fin a) (Fin a) ℂ)) P)) ν := by sorry
