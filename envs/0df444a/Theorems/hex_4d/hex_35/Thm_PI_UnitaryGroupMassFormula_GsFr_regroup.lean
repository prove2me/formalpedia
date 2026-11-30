-- Prove2me | Theorems.hex_4d.hex_35.Thm_PI_UnitaryGroupMassFormula_GsFr_regroup
-- name    : PI.UnitaryGroupMassFormula.GsFr.regroup
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:57:14.77533+00:00
-- url     : https://prove2.me/theorems/4d357b64-83e8-51c4-b3e7-7cef1620ed62
-- title:
--   Gs Fr: regroup
-- statement:
--   The Gs Fr construction uses the regroup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/GramSchmidtFrames/HermBvecEI.lean#L186-L201
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/GramSchmidtFrames/HermBvecEI.lean#L186-L201

import Definitions.hex_e0.hex_9f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_MemXspIff
import Definitions.hex_a0.hex_90.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_HermBvecEI
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.C6
open Matrix
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.GsFr
open PI.UnitaryGroupMassFormula.DLm.Gram
variable {k r : ℕ}

theorem PI.UnitaryGroupMassFormula.GsFr.regroup (M : B.Mat k r) (A C : Fin (r + 1) → ℂ) (U' : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ)
    (f : Fin (r + 1) → Fin (2 * r + k + 1) → ℂ) (h : ∀ c, ∑ b, U' c b * A b = C c) :
    ∑ b, A b • (M *ᵥ ∑ c, U' c b • f c) = M *ᵥ ∑ c, C c • f c := by sorry
