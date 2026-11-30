-- Prove2me | Theorems.hex_b5.hex_6f.Thm_PI_UnitaryGroupMassFormula_QuotNuSigma_pos_open_one_mul
-- name    : PI.UnitaryGroupMassFormula.QuotNuSigma.pos_open_one_mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-25T08:32:56.836088+00:00
-- url     : https://prove2.me/theorems/b56fe642-a59c-4eae-8d8b-6cbc74370ecf
-- title:
--   Quot Nu Sigma: pos open one mul
-- statement:
--   The Quot Nu Sigma construction uses the pos open one mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/QuotientSigmaFiniteness/SigmaFiniteOfWeil.lean#L42-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/QuotientSigmaFiniteness/SigmaFiniteOfWeil.lean#L42-L55

import Mathlib
import Definitions.hex_25.hex_9c.Def_Formalism_PeriodIntegrals_QuotNuSigma
import Definitions.hex_87.hex_7e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_QuotientSigmaFiniteness_SigmaFiniteOfWeil
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ENNReal Pointwise
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.QuotNuSigma
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

theorem PI.UnitaryGroupMassFormula.QuotNuSigma.pos_open_one_mul (A B : Set G) (μA μB : Measure G) [SigmaFinite μB]
    (hA0 : μA ≠ 0) (hAc : μA Aᶜ = 0) (hAi : ∀ s ∈ A, μA.map (fun x => s * x) = μA)
    (hB0 : μB ≠ 0) (hBc : μB Bᶜ = 0) (hBi : ∀ s ∈ B, μB.map (fun x => s * x) = μB)
    (U : Set G) (hU : IsOpen U) (h1 : (1 : G) ∈ U) :
    0 < ((μA.prod μB).map (fun p : G × G => p.1 * p.2)) U := by sorry
