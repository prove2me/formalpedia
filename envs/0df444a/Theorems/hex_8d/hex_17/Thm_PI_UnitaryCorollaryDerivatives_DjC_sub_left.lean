-- Prove2me | Theorems.hex_8d.hex_17.Thm_PI_UnitaryCorollaryDerivatives_DjC_sub_left
-- name    : PI.UnitaryCorollaryDerivatives.DjC.sub_left
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-25T13:48:36.646617+00:00
-- url     : https://prove2.me/theorems/8d177810-4564-50a2-8af0-e9ac67fa7ebe
-- title:
--   Dj C: sub left
-- statement:
--   The Dj C construction uses the sub left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/UnipotentCorrectionU1/DjCurveA.lean#L72-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/UnipotentCorrectionU1/DjCurveA.lean#L72-L77

import Definitions.hex_e6.hex_b8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnipotentCorrectionU1_CoreStar
import Definitions.hex_7d.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SumEqSumCompEmbedding
import Definitions.hex_da.hex_d4.Def_Lemmata_B110_ExistsMoved
import Definitions.hex_8c.hex_23.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnipotentCorrectionU1_DjCurveA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open PI PI.UnitaryCorollaryDerivatives PI.UnitaryCorollaryDerivatives.DjC
variable {N j : ℕ}

theorem PI.UnitaryCorollaryDerivatives.DjC.sub_left (e : Fin j ↪ Fin N) (col : Fin j → Fin N) (h E : Matrix (Fin N) (Fin N) ℂ)
    (hE : Pres (Set.range e)ᶜ E) :
    (Matrix.of fun a b => (E * h) (e a) (col b)) = sub e E * (Matrix.of fun a b => h (e a) (col b)) := by sorry
