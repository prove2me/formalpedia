-- Prove2me | Theorems.hex_91.hex_6e.Thm_PI_HwFix_Line_vanish_of
-- name    : PI.HwFix.Line.vanish_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T03:56:16.201364+00:00
-- url     : https://prove2.me/theorems/916e09a5-7a15-45d7-abdf-b6e520fe56e2
-- title:
--   Line: vanish of
-- statement:
--   The Line construction uses the vanish of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/HighestWeightFixedLine/HwFixedLineMain.lean#L126-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/HighestWeightFixedLine/HwFixedLineMain.lean#L126-L166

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

theorem PI.HwFix.Line.vanish_of [DecidableEq ι] (e : ι → MvPolynomial (Fin n × Fin n) ℂ) (p : ι → Fin n × Fin n → ℂ)
    (hp : ∀ τ, eval (p τ) (e τ) ≠ 0) (Q : Pol ℂ ι n)
    (hQ : ∀ τ y, ∃ c : ℂ, spec τ y Q = c • e τ) (h0 : eval (fun v => p v.1 v.2) Q = 0) : Q = 0 := by sorry
