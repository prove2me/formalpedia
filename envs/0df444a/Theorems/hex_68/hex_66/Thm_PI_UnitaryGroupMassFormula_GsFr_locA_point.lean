-- Prove2me | Theorems.hex_68.hex_66.Thm_PI_UnitaryGroupMassFormula_GsFr_locA_point
-- name    : PI.UnitaryGroupMassFormula.GsFr.locA_point
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:57:15.034754+00:00
-- url     : https://prove2.me/theorems/68661b29-6506-5e5c-99ea-8391332f0324
-- title:
--   Gs Fr: loc A point
-- statement:
--   The Gs Fr construction uses the loc A point property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/GramSchmidtFrames/GramSchmidtFramesLocal.lean#L17-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/GramSchmidtFrames/GramSchmidtFramesLocal.lean#L17-L109

import Definitions.hex_22.hex_2f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_WbPartOfInWb
import Definitions.hex_93.hex_ac.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_GramSchmidtFramesLocal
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
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.GsFr
open PI.UnitaryGroupMassFormula.DLm.Gram
variable {k r : ℕ}

theorem PI.UnitaryGroupMassFormula.GsFr.locA_point {z z' : Fin (2 * r + k + 1) → ℂ} (hz : C2.StdZ k r z) (hz' : C2.StdZ k r z')
    (D0 : GfBaseD k r z z') {y : B.Mat k r} (hy : y ∈ B.GV k r) (hG : 0 < Gf k r z z' y) {t : ℝ} (ht : 0 < t)
    (hom' : omW' k r z z' y = (t : ℂ) • D0.nu') :
    Hpk k r * (Am k r z z' D0.nu y)ᴴ * Hpk k r ∈ UWset k r z ∧
      Hpk k r * (Am k r z z' D0.nu y)ᴴ * Hpk k r * y ∈ gfSig D0 := by sorry
