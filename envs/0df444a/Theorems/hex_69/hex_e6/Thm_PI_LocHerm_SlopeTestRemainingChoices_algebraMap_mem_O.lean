-- Prove2me | Theorems.hex_69.hex_e6.Thm_PI_LocHerm_SlopeTestRemainingChoices_algebraMap_mem_O
-- name    : PI.LocHerm.SlopeTestRemainingChoices.algebraMap_mem_O
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T13:37:03.806391+00:00
-- url     : https://prove2.me/theorems/69e6762b-2d88-50ce-8cea-47c5293bd608
-- title:
--   Slope Test Remaining Choices: algebra Map mem O
-- statement:
--   The Slope Test Remaining Choices construction uses the algebra Map mem O property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/AlgebraMapMemO.lean#L27-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/AlgebraMapMemO.lean#L27-L28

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

theorem PI.LocHerm.SlopeTestRemainingChoices.algebraMap_mem_O (L : LocE F E) (a : 𝒪[F]) : algebraMap F E a ∈ L.O := by sorry
