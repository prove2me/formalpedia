-- Prove2me | Theorems.hex_ba.hex_30.Thm_GroundTheory_Automorphic_ArchWhittaker_norm_AdL_aT_inv_le
-- name    : GroundTheory.Automorphic.ArchWhittaker.norm_AdL_aT_inv_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T03:44:16.582422+00:00
-- url     : https://prove2.me/theorems/ba30fb62-8e0c-5066-9ffe-f963f78fe603
-- title:
--   Arch Whittaker: norm Ad L a T inv le
-- statement:
--   The Arch Whittaker construction uses the norm Ad L a T inv le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ArchimedeanWhittaker/HasDerivAtCompLog.lean#L354-L371
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ArchimedeanWhittaker/HasDerivAtCompLog.lean#L354-L371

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

theorem GroundTheory.Automorphic.ArchWhittaker.norm_AdL_aT_inv_le (t : ℝ) : ‖hGL2.AdL (aT t)⁻¹‖ ≤ Real.exp (2 * |t|) := by sorry
