-- Prove2me | Theorems.hex_a1.hex_be.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_etaF_cases
-- name    : PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.etaF_cases
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:54:44.71387+00:00
-- url     : https://prove2.me/theorems/a1be0811-4680-55cd-9dfe-4f6f545fed53
-- title:
--   Rows Mass W: eta F cases
-- statement:
--   The Rows Mass W construction uses the eta F cases property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/AbsNormSpanNatCast.lean#L81-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/AbsNormSpanNatCast.lean#L81-L84

import Mathlib
import Definitions.hex_3f.hex_ff.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_MassConstUniqueOne
import Definitions.hex_f7.hex_9d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_AbsNormSpanNatCast
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module
open Classical
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.CntFormula PI.UnitaryGroupMassFormula.CntFormula.RowsMassW
open Formalism.HermitianLattices.Ext.L3

theorem PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.etaF_cases (K F : Type) [Field K] [Field F] [Algebra F K] (𝔭 : Ideal (𝓞 F)) :
    etaF K F 𝔭 = 1 ∨ etaF K F 𝔭 = -1 := by sorry
