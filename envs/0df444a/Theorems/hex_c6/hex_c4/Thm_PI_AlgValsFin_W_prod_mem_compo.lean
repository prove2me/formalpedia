-- Prove2me | Theorems.hex_c6.hex_c4.Thm_PI_AlgValsFin_W_prod_mem_compo
-- name    : PI.AlgValsFin.W.prod_mem_compo
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-25T05:23:25.952782+00:00
-- url     : https://prove2.me/theorems/c6c422ef-191d-5881-9859-43b7096cfed8
-- title:
--   W: prod mem compo
-- statement:
--   The W construction uses the prod mem compo property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/AlgebraicValuesFinite/IsIntegralOfMemCompo.lean#L23-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/AlgebraicValuesFinite/IsIntegralOfMemCompo.lean#L23-L24

import Definitions.hex_5b.hex_f6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AlgebraicValuesFinite_ClassSame
import Definitions.hex_9b.hex_4f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AlgebraicValuesFinite_IsIntegralOfMemCompo
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.L2.Host
open PI PI.AlgValsFin PI.AlgValsFin.W
variable {L : Type} [Field L] [NumberField L]

theorem PI.AlgValsFin.W.prod_mem_compo (m : (L →+* ℂ) → ℤ) (k : L) : ∏ φ : L →+* ℂ, φ k ^ m φ ∈ compo L := by sorry
