-- Prove2me | Theorems.hex_9c.hex_46.Thm_PI_BICNZ_lim_conj_mul
-- name    : PI.BICNZ.lim_conj_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T15:47:32.381585+00:00
-- url     : https://prove2.me/theorems/9c462534-c1c0-43a7-8504-44523a60d256
-- title:
--   BICNZ: lim conj mul
-- statement:
--   The BICNZ construction uses the lim conj mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ArchimedeanCoefficientNonzero/LimRightLimit.lean#L38-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ArchimedeanCoefficientNonzero/LimRightLimit.lean#L38-L40

import Definitions.hex_0a.hex_86.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanCoefficientNonzero_MeasurableTripleProduct
import Definitions.hex_82.hex_3c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanCoefficientNonzero_LimRightLimit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set
open scoped InnerProductSpace ENNReal
noncomputable section
open PI PI.BICNZ
open Formalism.FourierDecayAlt.B Formalism.QuantumDeterminants Formalism.MainNotions.S.Pv.BetaCut
variable {k r : ℕ}

theorem PI.BICNZ.lim_conj_mul {H M : Mat k r} (hu : IsUnit H.det) : H * (H⁻¹ * M * H⁻¹⁻¹) = M * H := by sorry
