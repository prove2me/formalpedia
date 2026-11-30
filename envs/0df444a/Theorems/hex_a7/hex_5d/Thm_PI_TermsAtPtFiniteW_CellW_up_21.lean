-- Prove2me | Theorems.hex_a7.hex_5d.Thm_PI_TermsAtPtFiniteW_CellW_up_21
-- name    : PI.TermsAtPtFiniteW.CellW.up_21
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:51:48.1512+00:00
-- url     : https://prove2.me/theorems/a75d259a-3861-5b50-8bc1-84c38ce06629
-- title:
--   Cell W: up 21
-- statement:
--   The Cell W construction uses the up 21 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/TermsFiniteAtPoint/CellBlock.lean#L99-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/TermsFiniteAtPoint/CellBlock.lean#L99-L103

import Mathlib
import Definitions.hex_c8.hex_7c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermsFiniteAtPoint_CellBase
import Definitions.hex_0a.hex_19.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermsFiniteAtPoint_CellBlock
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
open NumberField Formalism.MainNotions.S Matrix
variable {E : Type} [Field E] [NumberField E]
variable {K : Type*} {s n : ℕ}
variable [CommRing K]

theorem PI.TermsAtPtFiniteW.CellW.up_21 {U : Matrix (Fin (s + n)) (Fin (s + n)) K} (h : IsUpUni U) :
    U.submatrix (Fin.natAdd s) (Fin.castAdd n) = 0 := by sorry
