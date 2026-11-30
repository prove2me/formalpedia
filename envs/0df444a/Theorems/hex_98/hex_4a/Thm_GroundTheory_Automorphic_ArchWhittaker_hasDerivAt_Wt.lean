-- Prove2me | Theorems.hex_98.hex_4a.Thm_GroundTheory_Automorphic_ArchWhittaker_hasDerivAt_Wt
-- name    : GroundTheory.Automorphic.ArchWhittaker.hasDerivAt_Wt
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T07:13:27.951421+00:00
-- url     : https://prove2.me/theorems/984aa6e1-8b33-4106-b290-c6743e98408a
-- title:
--   Arch Whittaker: has Deriv At Wt
-- statement:
--   The Arch Whittaker construction uses the has Deriv At Wt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ArchimedeanWhittaker/HasDerivAtCompLog.lean#L73-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ArchimedeanWhittaker/HasDerivAtCompLog.lean#L73-L91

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
variable (σ : UnitaryRep FiltrationCocycleLiftCriterion H)
variable (l : hGL2.smoothVectors (πσ σ) →ₗ[ℂ] ℂ)
variable {σ l}
variable (σ l)
variable {σ l}

theorem GroundTheory.Automorphic.ArchWhittaker.hasDerivAt_Wt (hl : hGL2.IsSmoothContinuous (πσ σ) l) {u : H} (hu : IsSm σ u) (t : ℝ) :
    HasDerivAt (Wt σ l u) (Wt σ l (dπ σ lH u) t) t := by sorry
