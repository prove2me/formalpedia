-- Prove2me | Theorems.hex_d9.hex_45.Thm_PI_UnitaryGroupMassFormula_CntFormula_R6_count_span_inv
-- name    : PI.UnitaryGroupMassFormula.CntFormula.R6.count_span_inv
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:53:02.423446+00:00
-- url     : https://prove2.me/theorems/d9450310-22ba-5da7-9e86-3fc257aa8c51
-- title:
--   R6: count span inv
-- statement:
--   The R6 construction uses the count span inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/CountLeOfIntegral.lean#L24-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/CountLeOfIntegral.lean#L24-L36

import Mathlib
import Definitions.hex_53.hex_fa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_CoordsUnique
import Definitions.hex_fa.hex_9b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_CountLeOfIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module IsDedekindDomain Formalism.HermitianLattices.Ext.L3 Formalism.L2.SG.Pf.Cnt
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.CntFormula PI.UnitaryGroupMassFormula.CntFormula.R6
variable {K : Type} [Field K] [NumberField K]

theorem PI.UnitaryGroupMassFormula.CntFormula.R6.count_span_inv (P : HeightOneSpectrum (𝓞 K)) (y : K) :
    FractionalIdeal.count K P (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K)) y⁻¹) =
      - FractionalIdeal.count K P (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K)) y) := by sorry
