-- Prove2me | Theorems.hex_b6.hex_17.Thm_P2M_PI_UnitaryGroupMassFormula_CntFormula_R6_prod_mem_prod__86dccfe9d734
-- name    : P2M_PI_UnitaryGroupMassFormula_CntFormula_R6_prod_mem_prod__86dccfe9d734
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:37:54.618957+00:00
-- url     : https://prove2.me/theorems/b61751b2-ba3c-57aa-b5b9-bb6f0dae8f13
-- title:
--   P2 M PI Unitary Group Mass Formula Cnt Formula R6 prod mem prod  86dccfe9d734: P2 M PI Unitary Group Mass Formula Cnt Formula R6 prod mem prod  86dccfe9d734
-- statement:
--   The P2 M PI Unitary Group Mass Formula Cnt Formula R6 prod mem prod  86dccfe9d734 construction uses the P2 M PI Unitary Group Mass Formula Cnt Formula R6 prod mem prod  86dccfe9d734 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/ExistsExactIdeal.lean#L97-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/ExistsExactIdeal.lean#L97-L106

import Mathlib
import Definitions.hex_92.hex_3c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_CountCoeEqMultiplicity
import Definitions.hex_68.hex_b6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_ExistsExactIdeal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module IsDedekindDomain
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.CntFormula PI.UnitaryGroupMassFormula.CntFormula.R6
variable {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K]

theorem P2M_PI_UnitaryGroupMassFormula_CntFormula_R6_prod_mem_prod__86dccfe9d734 {ι : Type*} (s : Finset ι) (𝔞 : ι → FractionalIdeal (nonZeroDivisors R) K)
    (m : ι → K) (hm : ∀ i, m i ∈ 𝔞 i) : ∏ i ∈ s, m i ∈ ∏ i ∈ s, 𝔞 i := by sorry

alias «PI».«UnitaryGroupMassFormula».«CntFormula».«R6».«prod_mem_prod'» := P2M_PI_UnitaryGroupMassFormula_CntFormula_R6_prod_mem_prod__86dccfe9d734
