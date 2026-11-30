-- Prove2me | Theorems.hex_63.hex_ba.Thm_PI_UnitaryGroupMassFormula_CntFormula_R6_gram_determinant_formula_alt
-- name    : PI.UnitaryGroupMassFormula.CntFormula.R6.gram_determinant_formula_alt
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:53:27.603891+00:00
-- url     : https://prove2.me/theorems/63babdd8-d7c8-566b-b03e-da5ace69e8dc
-- title:
--   R6: gram determinant formula alt
-- statement:
--   The R6 construction uses the gram determinant formula alt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/GramDeterminantFormula.lean#L126-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/GramDeterminantFormula.lean#L126-L151

import Mathlib
import Definitions.hex_7b.hex_43.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_DifferentIdealPowers
import Definitions.hex_ad.hex_c0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_GramDeterminantFormula
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Polynomial
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.CntFormula PI.UnitaryGroupMassFormula.CntFormula.R6
open Formalism.L2.SG.CntLocal Formalism.MainNotions.S
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem PI.UnitaryGroupMassFormula.CntFormula.R6.gram_determinant_formula_alt : DetGa := by sorry
