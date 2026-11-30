-- Prove2me | Theorems.hex_ab.hex_67.Thm_GroundTheory_Automorphic_ArchWhittaker_q_bounds
-- name    : GroundTheory.Automorphic.ArchWhittaker.q_bounds
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T03:44:13.248117+00:00
-- url     : https://prove2.me/theorems/ab67dced-d472-57b1-8b6e-997f165297ab
-- title:
--   Arch Whittaker: q bounds
-- statement:
--   The Arch Whittaker construction uses the q bounds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ArchimedeanWhittaker/HasDerivAtCompLog.lean#L407-L447
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ArchimedeanWhittaker/HasDerivAtCompLog.lean#L407-L447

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

theorem GroundTheory.Automorphic.ArchWhittaker.q_bounds {θ : ℝ} (hθ : θ ≠ 0) (A B : ℂ) : ∃ Y₀ > (0 : ℝ),
    (∀ y ≥ Y₀, (|θ| / 2) ^ 2 ≤ ((θ ^ 2 : ℝ) + A / y + B / y ^ 2 : ℂ).re) ∧
    (∀ y ≥ Y₀, ‖((θ ^ 2 : ℝ) + A / y + B / y ^ 2 : ℂ)‖ ≤ θ ^ 2 + ‖A‖ + ‖B‖) := by sorry
