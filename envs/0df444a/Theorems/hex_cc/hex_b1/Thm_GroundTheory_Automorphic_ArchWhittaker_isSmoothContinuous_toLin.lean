-- Prove2me | Theorems.hex_cc.hex_b1.Thm_GroundTheory_Automorphic_ArchWhittaker_isSmoothContinuous_toLin
-- name    : GroundTheory.Automorphic.ArchWhittaker.isSmoothContinuous_toLin
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T03:49:31.238652+00:00
-- url     : https://prove2.me/theorems/ccb10ca1-2c21-501b-9b1a-101fea31cf8c
-- title:
--   Arch Whittaker: is Smooth Continuous to Lin
-- statement:
--   The Arch Whittaker construction uses the is Smooth Continuous to Lin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ArchimedeanWhittaker/Uniqueness.lean#L210-L213
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ArchimedeanWhittaker/Uniqueness.lean#L210-L213

import Mathlib
import Definitions.hex_aa.hex_46.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_HasDerivAtCompLog
import Definitions.hex_ca.hex_38.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_Uniqueness
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.ArchWhittaker
open Matrix NormedSpace Complex MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Real InnerProductSpace ContDiff
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {σ : UnitaryRep FiltrationCocycleLiftCriterion H}

theorem GroundTheory.Automorphic.ArchWhittaker.isSmoothContinuous_toLin (l : hGL2.SmoothFrechet (πσ σ) →L[ℂ] ℂ) :
    hGL2.IsSmoothContinuous (πσ σ) (toLin l) := by sorry
