-- Prove2me | Theorems.hex_a1.hex_1f.Thm_Formalism_L2_SG_Pf_MeasInfW_isClosed_InN
-- name    : Formalism.L2.SG.Pf.MeasInfW.isClosed_InN
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T18:33:33.46616+00:00
-- url     : https://prove2.me/theorems/a11f07ad-588e-5384-9b7f-f50c76fa0700
-- title:
--   Meas Inf W: is Closed In N
-- statement:
--   The Meas Inf W construction uses the is Closed In N property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/InfiniteMeasureTransfer/Closed.lean#L22-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/InfiniteMeasureTransfer/Closed.lean#L22-L33

import Mathlib
import Definitions.hex_51.hex_0a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_InfiniteMeasureTransfer_MeasInfXferOf
import Definitions.hex_7a.hex_fe.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_InfiniteMeasureTransfer_Closed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.MeasInfW

theorem Formalism.L2.SG.Pf.MeasInfW.isClosed_InN {n r : ℕ} (ε : Fin n → Bool) (e : Fin r → Fin n → ℂ) (z : Fin n → ℂ) :
    IsClosed {M : Matrix (Fin n) (Fin n) ℂ | InN ε e z M} := by sorry
