-- Prove2me | Theorems.hex_5e.hex_40.Thm_PI_HwFix_Line_spec_fixed
-- name    : PI.HwFix.Line.spec_fixed
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T03:55:59.118055+00:00
-- url     : https://prove2.me/theorems/5e407743-19f3-4204-8b04-98c575548e28
-- title:
--   Line: spec fixed
-- statement:
--   The Line construction uses the spec fixed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/HighestWeightFixedLine/HwFixedLineMain.lean#L103-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/HighestWeightFixedLine/HwFixedLineMain.lean#L103-L124

import Mathlib
import Definitions.hex_b2.hex_2c.Def_Formalism_PeriodIntegrals_HwFixedLine
import Definitions.hex_5e.hex_b2.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_HwIrred
import Definitions.hex_a4.hex_6a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightFixedLine_HwFixedLineMain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.HwFix PI.HwFix.Line
open Formalism.BasicNotions Formalism.L2.DIV MvPolynomial
open scoped Matrix
variable {ι : Type} [Fintype ι] {n : ℕ}

theorem PI.HwFix.Line.spec_fixed [DecidableEq ι] (lam : ι → DomWeight n) (v : VV ℂ lam)
    (hv : ∀ g : ι → GL (Fin n) ℂ, MtwUni g → rhoK lam g v = v) (τ : ι) (y : ι × Fin n × Fin n → ℂ) :
    ∃ c : ℂ, spec τ y v.1 = c • extremal ℂ n (lam τ) := by sorry
