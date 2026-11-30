-- Prove2me | Theorems.hex_99.hex_0e.Thm_PI_OrbBoundFW_base_shift_idempotent
-- name    : PI.OrbBoundFW.base_shift_idempotent
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T15:24:12.571814+00:00
-- url     : https://prove2.me/theorems/990ea9f5-6a2e-5018-8689-065e2239e857
-- title:
--   Orb Bound FW: base shift idempotent
-- statement:
--   The Orb Bound FW construction uses the base shift idempotent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitValuationBounds/SummableTruncatedGeometric.lean#L23-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitValuationBounds/SummableTruncatedGeometric.lean#L23-L26

import Definitions.hex_fc.hex_ad.Def_Formalism_SharpRestriction_Divisibility_OrbitPlaces
import Definitions.hex_63.hex_ef.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitValuationBounds_SummableTruncatedGeometric
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open NumberField IsDedekindDomain Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions.G Formalism.MainNotions.OrbitPlaces
open PI PI.OrbBoundFW
variable {D : D7} {L : SizeData₂ D}

theorem PI.OrbBoundFW.base_shift_idempotent (X : Inst D L) (h t : HH D) : X.bs h (X.bs h t) = X.bs h t := by sorry
