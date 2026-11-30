-- Prove2me | Theorems.hex_98.hex_4a.Thm_PI_UnitaryGroupMassFormula_CntFormula_WbDefH_tau_hT
-- name    : PI.UnitaryGroupMassFormula.CntFormula.WbDefH.tau_hT
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:55:29.824891+00:00
-- url     : https://prove2.me/theorems/984ae93d-0ac9-58f5-94c8-c9f397b27797
-- title:
--   Wb Def H: tau h T
-- statement:
--   The Wb Def H construction uses the tau h T property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/CardLeOfNonpos.lean#L25-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/CardLeOfNonpos.lean#L25-L29

import Mathlib
import Definitions.hex_17.hex_33.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BlockEnds
import Definitions.hex_ea.hex_ef.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_CTEqConjTranspose
import Definitions.hex_dc.hex_03.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_CardLeOfNonpos
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField Module Formalism.BasicNotions
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.CntFormula PI.UnitaryGroupMassFormula.CntFormula.WbDefH
variable {E : Type} [Field E] [NumberField E] [StarRing E]

theorem PI.UnitaryGroupMassFormula.CntFormula.WbDefH.tau_hT (S : HSpace E) (τ : E →+* ℂ) (hτ : ∀ a, τ (star a) = starRingEnd ℂ (τ a)) (x y : S.V) :
    τ (S.hT x y) = star (ctau S τ x) ⬝ᵥ ((S.gram.map τ) *ᵥ ctau S τ y) := by sorry
