-- Prove2me | Theorems.hex_ae.hex_29.Thm_GlobalTheory_ThK_DetProdSatake_exists_unitary
-- name    : GlobalTheory.ThK.DetProdSatake.exists_unitary
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T07:37:41.392287+00:00
-- url     : https://prove2.me/theorems/ae29fd62-2f32-5338-afe8-b5fde1dec8a6
-- title:
--   Det Prod Satake: exists unitary
-- statement:
--   The Det Prod Satake construction uses the exists unitary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JacquetShalikaExcludesRatioGap.lean#L29-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JacquetShalikaExcludesRatioGap.lean#L29-L36

import Mathlib
import Definitions.hex_8f.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDetProdConstAt
import Definitions.hex_e5.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramifiedPrincipalSeriesIrreducibleStatement
import Definitions.hex_56.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEquivProdIrrTw
import Definitions.hex_6c.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParIndJacPlacing
import Definitions.hex_ae.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqOfHasValueAtInfinite
import Definitions.hex_d2.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacquetShalikaExcludesRatioGap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.DetProdSatake
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.ThK.DetProd ValuativeRel
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.ThK.DetProdSatake.exists_unitary {χ : kˣ →* ℂˣ} (h : IsUnram χ) {s : ℝ} (hs : ∀ u : kˣ, ‖(χ u : ℂ)‖ = nabs k u ^ s) :
    ∃ ψ : kˣ →* ℂˣ, IsUnram ψ ∧ (∀ u, ‖(ψ u : ℂ)‖ = 1) ∧ χ = ψ * absPow k (s : ℂ) := by sorry
