-- Prove2me | Theorems.hex_b3.hex_e9.Thm_GlobalTheory_TraceDiagonal_inner_projSum
-- name    : GlobalTheory.TraceDiagonal.inner_projSum
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T09:25:24.555493+00:00
-- url     : https://prove2.me/theorems/b3e95f85-9e97-5414-9912-5180b39d1ffc
-- title:
--   Trace Diagonal: inner proj Sum
-- statement:
--   The Trace Diagonal construction uses the inner proj Sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsCompOfIsTraceClass.lean#L90-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsCompOfIsTraceClass.lean#L90-L92

import Mathlib
import Definitions.hex_29.hex_e3.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_TraceKernelDecomposition
import Definitions.hex_66.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SetIntegralNormRmulLe
import Definitions.hex_3e.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegrableDescendOrbitSum
import Definitions.hex_52.hex_93.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KernelLocallyFiniteContinuous
import Definitions.hex_58.hex_83.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsCompOfIsTraceClass
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory ContinuousLinearMap Filter GlobalTheory.OpTrace GlobalTheory.AutomorphicL2Unitary GlobalTheory.Cusp GlobalTheory.IndefiniteRowSideFullHecke.TraceKernelDecomposition
open scoped InnerProductSpace Topology ComplexConjugate
open GlobalTheory GlobalTheory.TraceDiagonal
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
omit [CompleteSpace H]

theorem GlobalTheory.TraceDiagonal.inner_projSum {n : ℕ} (v : Fin n → H) (c : Fin n → ℝ) (b a : H) :
    ⟪b, projSum v c a⟫_ℂ = ∑ i, (c i : ℂ)⁻¹ * (⟪v i, a⟫_ℂ * ⟪b, v i⟫_ℂ) := by sorry
