-- Prove2me | Theorems.hex_60.hex_45.Thm_GroundTheory_Automorphic_ArchWhittaker_toLin_sub_smul
-- name    : GroundTheory.Automorphic.ArchWhittaker.toLin_sub_smul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T03:44:14.769875+00:00
-- url     : https://prove2.me/theorems/6045a5ae-4a6b-546b-a8e0-938219e7e8a3
-- title:
--   Arch Whittaker: to Lin sub smul
-- statement:
--   The Arch Whittaker construction uses the to Lin sub smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ArchimedeanWhittaker/Uniqueness.lean#L206-L208
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ArchimedeanWhittaker/Uniqueness.lean#L206-L208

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

theorem GroundTheory.Automorphic.ArchWhittaker.toLin_sub_smul (l l' : hGL2.SmoothFrechet (πσ σ) →L[ℂ] ℂ) (r : ℂ) :
    toLin (l - r • l') = toLin l - r • toLin l' := by sorry
