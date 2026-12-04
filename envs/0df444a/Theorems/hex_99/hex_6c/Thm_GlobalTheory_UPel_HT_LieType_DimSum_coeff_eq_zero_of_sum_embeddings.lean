-- Prove2me | Theorems.hex_99.hex_6c.Thm_GlobalTheory_UPel_HT_LieType_DimSum_coeff_eq_zero_of_sum_embeddings
-- name    : GlobalTheory.UPel.HT.LieType.DimSum.coeff_eq_zero_of_sum_embeddings
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T01:42:33.47986+00:00
-- url     : https://prove2.me/theorems/996ccbeb-e911-5015-8566-90b45a9c74c7
-- title:
--   Dim Sum: coeff eq zero of sum embeddings
-- statement:
--   The Dim Sum construction uses the coeff eq zero of sum embeddings property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankJointEigenspaceAddConjEqMul.lean#L81-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankJointEigenspaceAddConjEqMul.lean#L81-L94

import Mathlib
import Definitions.hex_87.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemEigSp
import Definitions.hex_f4.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceRingOfIntegersActionSumEmbeddingsEigenspaceStatement
import Definitions.hex_06.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceRingOfIntegersActionLatticeEqStatement
import Definitions.hex_40.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankJointEigenspaceAddConjEqMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.PELU
open scoped Matrix
open GlobalTheory.UPel.HT GlobalTheory.UPel.HT.LieType
noncomputable section
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.HT GlobalTheory.UPel.HT.LieType GlobalTheory.UPel.HT.LieType.DimSum

theorem GlobalTheory.UPel.HT.LieType.DimSum.coeff_eq_zero_of_sum_embeddings {F : Type} [Field F] [NumberField F] (a : (F →+* ℂ) → ℂ)
    (h : ∀ c : 𝓞 F, ∑ τ : F →+* ℂ, a τ * τ (c : F) = 0) (τ : F →+* ℂ) : a τ = 0 := by sorry
