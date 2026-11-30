-- Prove2me | Theorems.hex_8f.hex_2a.Thm_PI_UnitaryGroupMassFormula_GsFr_herm_add_X
-- name    : PI.UnitaryGroupMassFormula.GsFr.herm_add_X
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T14:26:27.941162+00:00
-- url     : https://prove2.me/theorems/8f2a7467-e045-5e85-b68d-e99aafd4028f
-- title:
--   Gs Fr: herm add X
-- statement:
--   The Gs Fr construction uses the herm add X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/GramSchmidtFrames/XiHermitianCofactorDet.lean#L171-L176
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/GramSchmidtFrames/XiHermitianCofactorDet.lean#L171-L176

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
variable {k r : ℕ}

theorem PI.UnitaryGroupMassFormula.GsFr.herm_add_X {p q x x' : Fin (2 * r + k + 1) → ℂ} (hp : inWb k r p) (hq : inWb k r q)
    (hx : x ∈ Xsp k r) (hx' : x' ∈ Xsp k r) :
    herm (Hpk k r) (p + x) (q + x') = herm (Hpk k r) p q := by sorry
