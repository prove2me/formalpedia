-- Prove2me | Theorems.hex_a2.hex_b2.Thm_PI_LocProdFormulaW_locProdFormula_of
-- name    : PI.LocProdFormulaW.locProdFormula_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T04:02:02.725503+00:00
-- url     : https://prove2.me/theorems/a2b2089b-cebb-4496-aeba-f33ec23e3126
-- title:
--   Loc Prod Formula W: loc Prod Formula of
-- statement:
--   The Loc Prod Formula W construction uses the loc Prod Formula of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalProductFormula/LocProdFormulaOf.lean#L7-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalProductFormula/LocProdFormulaOf.lean#L7-L9

import Mathlib
import Definitions.hex_29.hex_43.Def_Formalism_PeriodIntegrals_LocProdFormula
import Definitions.hex_a1.hex_92.Def_Formalism_PeriodIntegrals_ProdFormulaE
import Definitions.hex_98.hex_3c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalProductFormula_LocProdFormulaOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PI PI.LocProdFormulaW

theorem PI.LocProdFormulaW.locProdFormula_of (h : PI.ProdFormulaE.ProdFormulaE) : PI.LocProdFormula := by sorry
