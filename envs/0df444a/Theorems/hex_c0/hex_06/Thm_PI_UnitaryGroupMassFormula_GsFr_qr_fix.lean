-- Prove2me | Theorems.hex_c0.hex_06.Thm_PI_UnitaryGroupMassFormula_GsFr_qr_fix
-- name    : PI.UnitaryGroupMassFormula.GsFr.qr_fix
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T15:33:08.620174+00:00
-- url     : https://prove2.me/theorems/c00661d0-9118-51dd-af11-d3e2a6b8e9c4
-- title:
--   Gs Fr: qr fix
-- statement:
--   The Gs Fr construction uses the qr fix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/GramSchmidtFrames/XiHermitianCofactorDet.lean#L30-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/GramSchmidtFrames/XiHermitianCofactorDet.lean#L30-L31

import Definitions.hex_a9.hex_e1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_GsFramesOfLoc
import Definitions.hex_f9.hex_70.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_XiHermitianCofactorDet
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
variable {m : ℕ} (H : Matrix (Fin m) (Fin m) ℂ)

theorem PI.UnitaryGroupMassFormula.GsFr.qr_fix {u v : Fin m → ℂ} (c : ℂ) (h : herm H v u = 0) : qr H u c *ᵥ v = v := by sorry
