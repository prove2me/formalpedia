-- Prove2me | Theorems.hex_5f.hex_5d.Thm_PI_TermsAtPtFiniteW_CellW_lo_det
-- name    : PI.TermsAtPtFiniteW.CellW.lo_det
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T11:58:39.133395+00:00
-- url     : https://prove2.me/theorems/5f5d5151-c250-542c-8f55-16216bc6ff90
-- title:
--   Cell W: lo det
-- statement:
--   The Cell W construction uses the lo det property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/TermsFiniteAtPoint/CellBase.lean#L119-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/TermsFiniteAtPoint/CellBase.lean#L119-L121

import Mathlib
import Definitions.hex_e5.hex_fe.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermsFiniteAtPoint_CarrierRow
import Definitions.hex_c8.hex_7c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermsFiniteAtPoint_CellBase
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open PI PI.TermsAtPtFiniteW PI.TermsAtPtFiniteW.CellW
open NumberField Formalism.MainNotions.S
variable {E : Type} [Field E] [NumberField E]
variable {K : Type*} [Field K] {k : ℕ}

theorem PI.TermsAtPtFiniteW.CellW.lo_det {A : Matrix (Fin k) (Fin k) K} (hA : IsLoUni A) : A.det = 1 := by sorry
