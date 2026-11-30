-- Prove2me | Theorems.hex_68.hex_1b.Thm_PI_LocHerm_SlopeTestRemainingChoices_nm_ex
-- name    : PI.LocHerm.SlopeTestRemainingChoices.nm_ex
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T13:37:24.622791+00:00
-- url     : https://prove2.me/theorems/681b28a9-962c-45cf-9696-ccce3a4fa5e2
-- title:
--   Slope Test Remaining Choices: nm ex
-- statement:
--   The Slope Test Remaining Choices construction uses the nm ex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/AlgebraMapMemO.lean#L84-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/AlgebraMapMemO.lean#L84-L85

import Definitions.hex_e4.hex_bc.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LinQRawRange
import Definitions.hex_99.hex_a8.Def_Formalism_PeriodIntegrals_AlgebraMapMemO
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel MeasureTheory
open Formalism.MainNotions.S.Loc
open PI PI.LocHerm PI.LocHerm.SlopeTestRemainingChoices
open Polynomial Topology
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E]
variable (L : LocE F E)

theorem PI.LocHerm.SlopeTestRemainingChoices.nm_ex (x : E) : ∃ a : F, algebraMap F E a = x * L.cj x := by sorry
