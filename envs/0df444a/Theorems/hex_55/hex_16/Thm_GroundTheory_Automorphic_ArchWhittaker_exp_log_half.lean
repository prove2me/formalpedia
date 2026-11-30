-- Prove2me | Theorems.hex_55.hex_16.Thm_GroundTheory_Automorphic_ArchWhittaker_exp_log_half
-- name    : GroundTheory.Automorphic.ArchWhittaker.exp_log_half
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T14:51:00.601673+00:00
-- url     : https://prove2.me/theorems/5516a7d7-4629-58da-b566-78755579e4ac
-- title:
--   Arch Whittaker: exp log half
-- statement:
--   The Arch Whittaker construction uses the exp log half property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ArchimedeanWhittaker/HasDerivAtCompLog.lean#L404-L405
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ArchimedeanWhittaker/HasDerivAtCompLog.lean#L404-L405

import Mathlib
import Definitions.hex_25.hex_6e.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_Density
import Definitions.hex_3d.hex_68.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_WronskianEqZeroOfModerate
import Definitions.hex_aa.hex_46.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_HasDerivAtCompLog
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
variable {σ : UnitaryRep FiltrationCocycleLiftCriterion H} {l : hGL2.smoothVectors (πσ σ) →ₗ[ℂ] ℂ}

theorem GroundTheory.Automorphic.ArchWhittaker.exp_log_half {y : ℝ} (hy : 0 < y) : Real.exp (2 * (Real.log y / 2)) = y := by sorry
