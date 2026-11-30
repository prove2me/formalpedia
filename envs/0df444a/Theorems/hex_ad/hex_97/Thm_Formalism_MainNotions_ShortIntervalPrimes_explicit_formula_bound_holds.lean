-- Prove2me | Theorems.hex_ad.hex_97.Thm_Formalism_MainNotions_ShortIntervalPrimes_explicit_formula_bound_holds
-- name    : Formalism.MainNotions.ShortIntervalPrimes.explicit_formula_bound_holds
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T20:47:03.651952+00:00
-- url     : https://prove2.me/theorems/ad97aded-b4a9-5edd-bf46-673e89e0ac5d
-- title:
--   Short Interval Primes: explicit formula bound holds
-- statement:
--   The Short Interval Primes construction uses the explicit formula bound holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/UnitTraceSumBounds/FamilyExplicitFormulaHolds.lean#L6-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/UnitTraceSumBounds/FamilyExplicitFormulaHolds.lean#L6-L8

import Definitions.hex_b4.hex_b3.Def_Formalism_PeriodIntegrals_ExplicitFormulaCounts_ExplicitFormula
import Definitions.hex_b0.hex_98.Def_Formalism_SharpRestriction_GlobalSchurBounds_ShortIntervalPrimes
import Definitions.hex_0e.hex_eb.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_FamilyExplicitFormulaHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.ShortIntervalPrimes

theorem Formalism.MainNotions.ShortIntervalPrimes.explicit_formula_bound_holds : ∃ C : ℝ, 0 < C ∧ ∀ D : Formalism.BasicNotions.D7, adm7 D C := by sorry
