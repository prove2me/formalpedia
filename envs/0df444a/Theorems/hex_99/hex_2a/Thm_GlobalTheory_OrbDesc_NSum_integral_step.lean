-- Prove2me | Theorems.hex_99.hex_2a.Thm_GlobalTheory_OrbDesc_NSum_integral_step
-- name    : GlobalTheory.OrbDesc.NSum.integral_step
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T20:26:20.457045+00:00
-- url     : https://prove2.me/theorems/992aad50-7007-5157-b174-ab77a973d728
-- title:
--   NSum: integral step
-- statement:
--   The NSum construction uses the integral step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinsumUnipotentConjEqZeroOfConstantTermZero.lean#L160-L176
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinsumUnipotentConjEqZeroOfConstantTermZero.lean#L160-L176

import Mathlib
import Definitions.hex_93.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MaxWeightGL1EqOne
import Definitions.hex_ce.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockParOpp
import Definitions.hex_d9.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocPartMul
import Definitions.hex_df.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinsumUnipotentConjEqZeroOfConstantTermZero
import Theorems.hex_22.hex_e9.Thm_Formalism_FrobeniusOrbits_Final_real

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.OrbDesc GlobalTheory.OrbDesc.NSum
variable {K : Type} [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K] [MeasurableSpace K]
  [BorelSpace K] {a b : ℕ}

theorem GlobalTheory.OrbDesc.NSum.integral_step {V : Type} [AddGroup V] [MeasurableSpace V] [MeasurableAdd V] (μ : Measure V)
    [μ.IsAddLeftInvariant] (M : Set V) (hM : MeasurableSet M) (hfin : μ M ≠ ⊤) {Q : Type} (F : Finset Q)
    (w : Q → ℂ) (x : Q → V) :
    ∫ X, (∑ q ∈ F, if -x q + X ∈ M then w q else 0) ∂μ = μ.real M * ∑ q ∈ F, w q := by sorry
