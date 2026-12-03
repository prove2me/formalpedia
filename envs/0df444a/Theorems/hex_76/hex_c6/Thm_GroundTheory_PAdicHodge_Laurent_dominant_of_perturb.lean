-- Prove2me | Theorems.hex_76.hex_c6.Thm_GroundTheory_PAdicHodge_Laurent_dominant_of_perturb
-- name    : GroundTheory.PAdicHodge.Laurent.dominant_of_perturb
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T05:32:13.405956+00:00
-- url     : https://prove2.me/theorems/76c65569-6789-5998-85ec-ec1fd82ea095
-- title:
--   Laurent: dominant of perturb
-- statement:
--   The Laurent construction uses the dominant of perturb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/RobbaPreparation.lean#L56-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/RobbaPreparation.lean#L56-L72

import Mathlib
import Definitions.hex_7d.hex_1f.Def_GroundTheory_PAdicHodge_RobbaSeries
import Definitions.hex_41.hex_ba.Def_GroundTheory_PAdicHodge_HighIndexSingleZeroOne
import Definitions.hex_8e.hex_bb.Def_GroundTheory_PAdicHodge_RobbaBounded
import Definitions.hex_41.hex_d4.Def_GroundTheory_PAdicHodge_RobbaNewton
import Definitions.hex_94.hex_78.Def_GroundTheory_PAdicHodge_RobbaClosed
import Definitions.hex_84.hex_ea.Def_GroundTheory_PAdicHodge_RobbaDivision
import Definitions.hex_ec.hex_d1.Def_GroundTheory_PAdicHodge_RobbaPreparation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open Filter Topology Laurent
set_option linter.unusedSectionVars false
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
open GroundTheory.PAdicHodge.Laurent
variable {a : ℤ → K} {ρ : ℝ}

theorem GroundTheory.PAdicHodge.Laurent.dominant_of_perturb {P₀ P : ℤ → K} {N : ℤ} {F : ℝ} (hρ : 0 < ρ)
    (hN : ‖P₀ N‖ * ρ ^ N = F) (hF : 0 < F) (hdom : ∀ i, ‖P₀ i‖ * ρ ^ i ≤ F)
    (hδ : ∀ i, ‖(P - P₀) i‖ * ρ ^ i < F) :
    ‖P N‖ * ρ ^ N = F ∧ ∀ i, ‖P i‖ * ρ ^ i ≤ F := by sorry
