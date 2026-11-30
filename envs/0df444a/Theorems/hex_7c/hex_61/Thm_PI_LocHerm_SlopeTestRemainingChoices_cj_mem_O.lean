-- Prove2me | Theorems.hex_7c.hex_61.Thm_PI_LocHerm_SlopeTestRemainingChoices_cj_mem_O
-- name    : PI.LocHerm.SlopeTestRemainingChoices.cj_mem_O
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T13:37:29.684427+00:00
-- url     : https://prove2.me/theorems/7c611bb6-0f75-4720-8714-1e26eb6c7812
-- title:
--   Slope Test Remaining Choices: cj mem O
-- statement:
--   The Slope Test Remaining Choices construction uses the cj mem O property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/AlgebraMapMemO.lean#L43-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/AlgebraMapMemO.lean#L43-L53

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

theorem PI.LocHerm.SlopeTestRemainingChoices.cj_mem_O (L : LocE F E) (x : E) (h : x ∈ L.O) : L.cj x ∈ L.O := by sorry
