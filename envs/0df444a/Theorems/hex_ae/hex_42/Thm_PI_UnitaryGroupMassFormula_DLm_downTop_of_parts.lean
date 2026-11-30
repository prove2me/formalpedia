-- Prove2me | Theorems.hex_ae.hex_42.Thm_PI_UnitaryGroupMassFormula_DLm_downTop_of_parts
-- name    : PI.UnitaryGroupMassFormula.DLm.downTop_of_parts
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T07:55:52.836798+00:00
-- url     : https://prove2.me/theorems/ae4296f5-d72d-5a48-91dc-d01aa28012e4
-- title:
--   DLm: down Top of parts
-- statement:
--   The DLm construction uses the down Top of parts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/DensityLemma/PDownTop.lean#L78-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/DensityLemma/PDownTop.lean#L78-L166

import Definitions.hex_a8.hex_46.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DensityLemma_DensLemmaOfCut
import Definitions.hex_8f.hex_35.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DensityLemma_PDownTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.C6
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.DLm
attribute [instance] TopModel.ng TopModel.ns TopModel.cs

theorem PI.UnitaryGroupMassFormula.DLm.downTop_of_parts (hU : U.UseGermTop) (hAv : AveragingZero) (hT : DensThreshTop)
    (hD : ∀ C₂ : ℕ, ∃ C CV₀ : ℕ, ∀ CV, CV₀ ≤ CV → TopDensity C₂ C CV) :
    ∃ C₀ : ℕ, ∀ CV, C₀ ≤ CV → DownTop CV := by sorry
