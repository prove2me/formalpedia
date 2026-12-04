-- Prove2me | Theorems.hex_4e.hex_35.Thm_PI_HwFix_UnitaryGroupMassFormula_detTwK_ne
-- name    : PI.HwFix.UnitaryGroupMassFormula.detTwK_ne
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T03:46:18.600178+00:00
-- url     : https://prove2.me/theorems/4e350314-3a88-5d7c-879e-84fc45459ce4
-- title:
--   Unitary Group Mass Formula: det Tw K ne
-- statement:
--   The Unitary Group Mass Formula construction uses the det Tw K ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/HighestWeightFixedVectors/HwFixedExMain.lean#L28-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/HighestWeightFixedVectors/HwFixedExMain.lean#L28-L31

import Definitions.hex_b2.hex_2c.Def_Formalism_PeriodIntegrals_HwFixedLine
import Definitions.hex_96.hex_cc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightFixedVectors_MonomialMemGe
import Definitions.hex_57.hex_3c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightFixedVectors_HwFixedExMain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.L2.DIV MvPolynomial Matrix
open PI PI.HwFix PI.HwFix.UnitaryGroupMassFormula

theorem PI.HwFix.UnitaryGroupMassFormula.detTwK_ne {ι : Type} [Fintype ι] {n : ℕ} (lam : ι → DomWeight n) (g : ι → GL (Fin n) ℂ) :
    detTwK lam g ≠ 0 := by sorry
