-- Prove2me | Theorems.hex_9c.hex_44.Thm_PI_HwFix_Line_eval_spec
-- name    : PI.HwFix.Line.eval_spec
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T04:07:27.63585+00:00
-- url     : https://prove2.me/theorems/9c443631-c564-57dd-ae2d-25f60df484a5
-- title:
--   Line: eval spec
-- statement:
--   The Line construction uses the eval spec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/HighestWeightFixedLine/HwFixedLineMain.lean#L19-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/HighestWeightFixedLine/HwFixedLineMain.lean#L19-L27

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
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}

theorem PI.HwFix.Line.eval_spec (τ : ι) (y : ι × Fin n × Fin n → ℂ) (z : Fin n × Fin n → ℂ) (P : Pol ℂ ι n) :
    eval z (spec τ y P) = eval (fun v => if v.1 = τ then z v.2 else y v) P := by sorry
