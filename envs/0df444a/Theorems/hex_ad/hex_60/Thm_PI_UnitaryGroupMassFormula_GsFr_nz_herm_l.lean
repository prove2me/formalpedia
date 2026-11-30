-- Prove2me | Theorems.hex_ad.hex_60.Thm_PI_UnitaryGroupMassFormula_GsFr_nz_herm_l
-- name    : PI.UnitaryGroupMassFormula.GsFr.nz_herm_l
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T12:29:18.435824+00:00
-- url     : https://prove2.me/theorems/ad60aeab-2875-5722-b7ab-fce673c5f465
-- title:
--   Gs Fr: nz herm l
-- statement:
--   The Gs Fr construction uses the nz herm l property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/GramSchmidtFrames/HmSelfRe.lean#L163-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/GramSchmidtFrames/HmSelfRe.lean#L163-L166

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

theorem PI.UnitaryGroupMassFormula.GsFr.nz_herm_l (p w : Fin (2 * r + k + 1) → ℂ) :
    herm (Hpk k r) (nz k r p) w = (((Real.sqrt (herm (Hpk k r) p p).re)⁻¹ : ℝ) : ℂ) * herm (Hpk k r) p w := by sorry
