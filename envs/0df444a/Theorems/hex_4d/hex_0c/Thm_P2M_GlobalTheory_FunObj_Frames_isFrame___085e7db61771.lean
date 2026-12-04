-- Prove2me | Theorems.hex_4d.hex_0c.Thm_P2M_GlobalTheory_FunObj_Frames_isFrame___085e7db61771
-- name    : P2M_GlobalTheory_FunObj_Frames_isFrame___085e7db61771
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T04:43:23.184864+00:00
-- url     : https://prove2.me/theorems/4d0c950f-813c-5cdf-a16d-08c10904a8cb
-- title:
--   P2 M Global Theory Fun Obj Frames is Frame   085e7db61771: P2 M Global Theory Fun Obj Frames is Frame   085e7db61771
-- statement:
--   The P2 M Global Theory Fun Obj Frames is Frame   085e7db61771 construction uses the P2 M Global Theory Fun Obj Frames is Frame   085e7db61771 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsGivenStageEqOne.lean#L249-L259
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsGivenStageEqOne.lean#L249-L259

import Mathlib
import Definitions.hex_f9.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BasePlaceNotMemChiGridBadPlaces
import Definitions.hex_fa.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RankEqCardIffExistsFrameMatrixFirstColumnBlock
import Definitions.hex_4c.hex_28.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_StandardOrderExtendedBasisApplyLowBlock
import Definitions.hex_b0.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsContinuousPadic
import Definitions.hex_68.hex_28.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LatSelfDualOfUnimod
import Definitions.hex_a8.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsGivenStageEqOne
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix
open scoped TensorProduct nonZeroDivisors Pointwise
open GlobalTheory GlobalTheory.FunObj
open GlobalTheory.ChiGrid GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StepData GlobalTheory.StdFrames Formalism.L2.Host Formalism.L2.DIV ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts}
attribute [local instance] borelKw
attribute [local instance] borelSpaceKw
open GlobalTheory.FunObj.Frames
variable {G : GridData L sc} (B : Frames G)

theorem P2M_GlobalTheory_FunObj_Frames_isFrame___085e7db61771 {μ₀ : T} (hL : L.Is μ₀) {i j : ℕ} (hi : i ≤ D.R.m) (hj : j ≤ D.R.m) :
    IsFrame (B.β i j) (G.Λ (.grid i j)) := by sorry

alias «GlobalTheory».«FunObj».«Frames».«isFrame_β» := P2M_GlobalTheory_FunObj_Frames_isFrame___085e7db61771
