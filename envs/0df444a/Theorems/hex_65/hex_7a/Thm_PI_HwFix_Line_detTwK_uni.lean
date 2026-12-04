-- Prove2me | Theorems.hex_65.hex_7a.Thm_PI_HwFix_Line_detTwK_uni
-- name    : PI.HwFix.Line.detTwK_uni
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T03:52:59.357542+00:00
-- url     : https://prove2.me/theorems/657a28da-292d-4d15-963e-157b542abb43
-- title:
--   Line: det Tw K uni
-- statement:
--   The Line construction uses the det Tw K uni property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/HighestWeightFixedLine/HwFixedLineMain.lean#L93-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/HighestWeightFixedLine/HwFixedLineMain.lean#L93-L98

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

theorem PI.HwFix.Line.detTwK_uni (lam : ι → DomWeight n) (g : ι → GL (Fin n) ℂ) (hg : MtwUni g) : detTwK lam g = 1 := by sorry
