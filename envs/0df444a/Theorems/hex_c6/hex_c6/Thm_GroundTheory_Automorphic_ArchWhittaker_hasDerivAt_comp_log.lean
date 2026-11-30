-- Prove2me | Theorems.hex_c6.hex_c6.Thm_GroundTheory_Automorphic_ArchWhittaker_hasDerivAt_comp_log
-- name    : GroundTheory.Automorphic.ArchWhittaker.hasDerivAt_comp_log
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T14:50:59.820326+00:00
-- url     : https://prove2.me/theorems/c6c68153-c2b1-5ace-a839-75649ce4e9bd
-- title:
--   Arch Whittaker: has Deriv At comp log
-- statement:
--   The Arch Whittaker construction uses the has Deriv At comp log property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ArchimedeanWhittaker/HasDerivAtCompLog.lean#L392-L402
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ArchimedeanWhittaker/HasDerivAtCompLog.lean#L392-L402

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

theorem GroundTheory.Automorphic.ArchWhittaker.hasDerivAt_comp_log {F F' : ℝ → ℂ} {t₀ : ℝ} {y : ℝ} (hy : 0 < y)
    (hF : HasDerivAt F (F' t₀) t₀) (ht : t₀ = Real.log y / 2) :
    HasDerivAt (fun y => F (Real.log y / 2)) (F' t₀ / (2 * y)) y := by sorry
