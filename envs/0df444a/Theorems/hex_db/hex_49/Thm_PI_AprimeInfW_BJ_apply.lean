-- Prove2me | Theorems.hex_db.hex_49.Thm_PI_AprimeInfW_BJ_apply
-- name    : PI.AprimeInfW.BJ_apply
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T04:48:56.734677+00:00
-- url     : https://prove2.me/theorems/db49a23e-6ba3-5fd4-a402-28a7451517e1
-- title:
--   Aprime Inf W: BJ apply
-- statement:
--   The Aprime Inf W construction uses the BJ apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ArchimedeanOrbitMeasures/ExistsOrthonormalPerp.lean#L24-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ArchimedeanOrbitMeasures/ExistsOrthonormalPerp.lean#L24-L24

import Mathlib
import Definitions.hex_c9.hex_ae.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_GoodChartExOfWitt
import Definitions.hex_41.hex_d7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_PerpPosV
import Definitions.hex_c3.hex_85.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_WittExtensionTheorem
import Definitions.hex_2e.hex_48.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HermitianDiagonalization_ExistsOrthogonalFamily
import Definitions.hex_27.hex_40.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_ExistsOrthonormalPerp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.AprimeInfW
open Matrix Finset
variable {n : ℕ} (ε : Fin n → Bool)

theorem PI.AprimeInfW.BJ_apply (x y : Fin n → ℂ) : BJ ε x y = star x ⬝ᵥ (Formalism.REAL.Jm ε *ᵥ y) := by sorry
