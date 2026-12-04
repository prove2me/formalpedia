-- Prove2me | Theorems.hex_6f.hex_3d.Thm_PI_HwFix_UnitaryGroupMassFormula_detTwK_uni
-- name    : PI.HwFix.UnitaryGroupMassFormula.detTwK_uni
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T03:38:53.347422+00:00
-- url     : https://prove2.me/theorems/6f3d6a08-8317-4ae9-9a72-419cfbd9cf91
-- title:
--   Unitary Group Mass Formula: det Tw K uni
-- statement:
--   The Unitary Group Mass Formula construction uses the det Tw K uni property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/HighestWeightFixedVectors/HwFixedExMain.lean#L33-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/HighestWeightFixedVectors/HwFixedExMain.lean#L33-L43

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

theorem PI.HwFix.UnitaryGroupMassFormula.detTwK_uni {ι : Type} [Fintype ι] {n : ℕ} (lam : ι → DomWeight n) (g : ι → GL (Fin n) ℂ) (hg : MtwUni g) :
    detTwK lam g = 1 := by sorry
