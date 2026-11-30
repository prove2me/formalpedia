-- Prove2me | Theorems.hex_9f.hex_2e.Thm_PI_ProdFormulaE_normLoc_of
-- name    : PI.ProdFormulaE.normLoc_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-25T08:19:20.908362+00:00
-- url     : https://prove2.me/theorems/9f2e7849-a829-5b50-9c79-a66a10fb9005
-- title:
--   Prod Formula E: norm Loc of
-- statement:
--   The Prod Formula E construction uses the norm Loc of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ProductFormulaHaar/NormSt.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ProductFormulaHaar/NormSt.lean#L11-L12

import Mathlib
import Definitions.hex_27.hex_c4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ProductFormulaHaar_ResCharIff
import Definitions.hex_c6.hex_65.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ProductFormulaHaar_ModFIotaFinitePlace
import Definitions.hex_0c.hex_58.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ProductFormulaHaar_NormIndex
import Definitions.hex_ba.hex_5d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ProductFormulaHaar_CardQuotientEqAbsNorm
import Definitions.hex_4a.hex_5b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ProductFormulaHaar_NormSt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsDedekindDomain NumberField
open PI PI.ProdFormulaE

theorem PI.ProdFormulaE.normLoc_of (hI : IndexFormula) (hC : CardStep) : St.NormLoc := by sorry
