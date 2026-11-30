-- Prove2me | Theorems.hex_d0.hex_ff.Thm_PI_LocHerm_SlopeTestRemainingChoices_mem_OF_of_mem_O
-- name    : PI.LocHerm.SlopeTestRemainingChoices.mem_OF_of_mem_O
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T23:10:52.380896+00:00
-- url     : https://prove2.me/theorems/d0ff8833-49ef-4a74-881a-6cf7371649b1
-- title:
--   Slope Test Remaining Choices: mem OF of mem O
-- statement:
--   The Slope Test Remaining Choices construction uses the mem OF of mem O property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/AlgebraMapMemO.lean#L30-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/AlgebraMapMemO.lean#L30-L41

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

theorem PI.LocHerm.SlopeTestRemainingChoices.mem_OF_of_mem_O [Nontrivial E] (L : LocE F E) (a : F) (h : algebraMap F E a ∈ L.O) : a ∈ 𝒪[F] := by sorry
