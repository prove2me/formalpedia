-- Prove2me | Theorems.hex_c4.hex_f1.Thm_PI_UnitaryGroupMassFormula_GsFr_pOut_inWb
-- name    : PI.UnitaryGroupMassFormula.GsFr.pOut_inWb
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:56:49.900219+00:00
-- url     : https://prove2.me/theorems/c4f14aff-bb61-5913-9d3e-6b005ad97684
-- title:
--   Gs Fr: p Out in Wb
-- statement:
--   The Gs Fr construction uses the p Out in Wb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/GramSchmidtFrames/HmSelfRe.lean#L147-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/GramSchmidtFrames/HmSelfRe.lean#L147-L150

import Definitions.hex_68.hex_23.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_IsotropicSubspaceEqPrimed
import Definitions.hex_a9.hex_91.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_HmSelfRe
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

theorem PI.UnitaryGroupMassFormula.GsFr.pOut_inWb {z v : Fin (2 * r + k + 1) → ℂ} (hz : inWb k r z) (hv : inWb k r v) : inWb k r (pOut k r z v) := by sorry
