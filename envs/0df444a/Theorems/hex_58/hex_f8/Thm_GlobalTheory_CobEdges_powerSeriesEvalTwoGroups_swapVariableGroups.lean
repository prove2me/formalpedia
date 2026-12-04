-- Prove2me | Theorems.hex_58.hex_f8.Thm_GlobalTheory_CobEdges_powerSeriesEvalTwoGroups_swapVariableGroups
-- name    : GlobalTheory.CobEdges.powerSeriesEvalTwoGroups_swapVariableGroups
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T00:06:58.393625+00:00
-- url     : https://prove2.me/theorems/58f8ebac-ac62-5142-87c4-ce9bed0d148a
-- title:
--   Cob Edges: power Series Eval Two Groups swap Variable Groups
-- statement:
--   The Cob Edges construction uses the power Series Eval Two Groups swap Variable Groups property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoeffEdgesMemOfCoboundaryTwoCoeffsInIdeal.lean#L110-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoeffEdgesMemOfCoboundaryTwoCoeffsInIdeal.lean#L110-L121

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_22.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffEdgesMemOfCoboundaryTwoCoeffsInIdeal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog
open GlobalTheory GlobalTheory.CobEdges
variable {R : Type} [CommRing R] {d : ℕ} {τ : Type}

theorem GlobalTheory.CobEdges.powerSeriesEvalTwoGroups_swapVariableGroups (c : MvPowerSeries (Fin d ⊕ Fin d) R) {u v : Fin d → MvPowerSeries τ R}
    (hu : ∀ i, constantCoeff (u i) = 0) (hv : ∀ i, constantCoeff (v i) = 0) :
    at2 (swap c) u v = at2 c v u := by sorry
