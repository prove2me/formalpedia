-- Prove2me | Theorems.hex_51.hex_22.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_isMaximal_of_mem_nfT
-- name    : PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.isMaximal_of_mem_nfT
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T15:28:25.662895+00:00
-- url     : https://prove2.me/theorems/5122224c-160a-5503-baa6-e866bc910f35
-- title:
--   Rows Mass W: is Maximal of mem nf T
-- statement:
--   The Rows Mass W construction uses the is Maximal of mem nf T property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/AbsNormSpanNatCast.lean#L32-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/AbsNormSpanNatCast.lean#L32-L38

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
variable {F : Type} [Field F] [NumberField F]

theorem PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.isMaximal_of_mem_nfT {T : ℕ} (hT : 0 < T) {P : Ideal (𝓞 F)} (h : P ∈ nfT F T) :
    P.IsMaximal := by sorry
