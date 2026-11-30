-- Prove2me | Theorems.hex_82.hex_67.Thm_PI_UnitaryGroupMassFormula_CntFormula_R6_sStable_prod
-- name    : PI.UnitaryGroupMassFormula.CntFormula.R6.sStable_prod
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:54:23.126227+00:00
-- url     : https://prove2.me/theorems/8267a0f8-2666-5719-ad30-1d678a29fa73
-- title:
--   R6: s Stable prod
-- statement:
--   The R6 construction uses the s Stable prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/CoordsUnique.lean#L58-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/CoordsUnique.lean#L58-L67

import Mathlib
import Definitions.hex_68.hex_b6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_ExistsExactIdeal
import Definitions.hex_39.hex_b0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_LinearIndependentOfDetGram
import Definitions.hex_20.hex_ce.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_DifferentIdealPowersNeZero
import Definitions.hex_53.hex_fa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_CoordsUnique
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

theorem PI.UnitaryGroupMassFormula.CntFormula.R6.sStable_prod {K : Type} [Field K] [NumberField K] [StarRing K] {ι : Type} (s : Finset ι)
    (𝔞 : ι → FractionalIdeal (nonZeroDivisors (𝓞 K)) K) (h : ∀ i, SStable (𝔞 i)) : SStable (∏ i ∈ s, 𝔞 i) := by sorry
