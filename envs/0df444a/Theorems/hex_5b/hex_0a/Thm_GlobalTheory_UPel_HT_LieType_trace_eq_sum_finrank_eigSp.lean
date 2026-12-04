-- Prove2me | Theorems.hex_5b.hex_0a.Thm_GlobalTheory_UPel_HT_LieType_trace_eq_sum_finrank_eigSp
-- name    : GlobalTheory.UPel.HT.LieType.trace_eq_sum_finrank_eigSp
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T05:40:41.780483+00:00
-- url     : https://prove2.me/theorems/5b0adbba-6d9a-5fd2-8975-5aa4fa826483
-- title:
--   Lie Type: trace eq sum finrank eig Sp
-- statement:
--   The Lie Type construction uses the trace eq sum finrank eig Sp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TraceRingOfIntegersActionSumEmbeddingsEigenspace.lean#L23-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TraceRingOfIntegersActionSumEmbeddingsEigenspace.lean#L23-L101

import Mathlib
import Definitions.hex_87.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemEigSp
import Definitions.hex_b0.hex_d8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_LieBridgeC
import Definitions.hex_be.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceRingOfIntegersActionSumEmbeddingsEigenspace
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
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.HT GlobalTheory.UPel.HT.LieType
open Polynomial

theorem GlobalTheory.UPel.HT.LieType.trace_eq_sum_finrank_eigSp : ∀ (F : Type) [Field F] [NumberField F] (g : ℕ)
    (φ : 𝓞 F →+* Matrix (Fin g) (Fin g) ℂ) (c : 𝓞 F),
    (φ c).trace = ∑ τ : F →+* ℂ, (Module.finrank ℂ (eigSp φ τ) : ℂ) * τ (c : F) := by sorry
