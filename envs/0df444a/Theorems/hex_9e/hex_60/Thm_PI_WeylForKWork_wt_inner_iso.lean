-- Prove2me | Theorems.hex_9e.hex_60.Thm_PI_WeylForKWork_wt_inner_iso
-- name    : PI.WeylForKWork.wt_inner_iso
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-25T08:45:37.066997+00:00
-- url     : https://prove2.me/theorems/9e60e1ef-1628-4060-803a-627025861f8f
-- title:
--   Weyl For KWork: wt inner iso
-- statement:
--   The Weyl For KWork construction uses the wt inner iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/WeylFormulaCompact/Weights.lean#L60-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/WeylFormulaCompact/Weights.lean#L60-L62

import Definitions.hex_56.hex_b8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeylFormulaCompact_FormulaStep
import Definitions.hex_f8.hex_0f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeylFormulaCompact_TrivKtype
import Definitions.hex_44.hex_3c.Def_Lemmata_GeneralBFactLeftVariant_Imports
import Definitions.hex_76.hex_6f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeylFormulaCompact_Weights
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.WeylForKWork
open PI PI.UpqRep Matrix
open scoped InnerProductSpace

theorem PI.WeylForKWork.wt_inner_iso {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (T : H →L[ℂ] H)
    (hT : ∀ v, ‖T v‖ = ‖v‖) (x y : H) : ⟪T x, T y⟫_ℂ = ⟪x, y⟫_ℂ := by sorry
