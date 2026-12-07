-- Prove2me | Theorems.hex_c1.hex_b0.Thm_GlobalTheory_CompanionTheory_PrimalIntC_measurable_innQ
-- name    : GlobalTheory.CompanionTheory.PrimalIntC.measurable_innQ
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:21:38.298144+00:00
-- url     : https://prove2.me/theorems/c1b0ba58-0ca1-5a7d-99ee-5fb7f79b95ef
-- title:
--   Primal Int C: measurable inn Q
-- statement:
--   The Primal Int C construction uses the measurable inn Q property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PrimitiveIntegrableComplex.lean#L90-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PrimitiveIntegrableComplex.lean#L90-L108

import Mathlib
import Definitions.hex_5c.hex_cc.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_GammaSplitting_ComplexMatrixMajorantIntegrable
import Definitions.hex_95.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TateLocalL1
import Definitions.hex_22.hex_78.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PrimitiveIntegrableComplex
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open Ad3 Ad3.K Ad3.K.LC Ad3.K.LC.C
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PrimalIntC

theorem GlobalTheory.CompanionTheory.PrimalIntC.measurable_innQ {Q : Type*} [MeasurableSpace Q] (Ψ : Sw) (H : Q → M22)
    (V : Q → Fin 2 → ℂ) (hH : Measurable H) (hV : Measurable V) :
    Measurable fun r => innQ Ψ 1 (H r) 1 (V r) := by sorry
