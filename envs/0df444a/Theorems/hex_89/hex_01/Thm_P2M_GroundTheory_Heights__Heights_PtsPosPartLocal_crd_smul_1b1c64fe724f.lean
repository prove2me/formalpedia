-- Prove2me | Theorems.hex_89.hex_01.Thm_P2M_GroundTheory_Heights__Heights_PtsPosPartLocal_crd_smul_1b1c64fe724f
-- name    : P2M_GroundTheory_Heights__Heights_PtsPosPartLocal_crd_smul_1b1c64fe724f
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-25T04:51:50.518557+00:00
-- url     : https://prove2.me/theorems/890156d9-a11a-4f33-a32c-b601df441bd1
-- title:
--   P2 M Ground Theory Heights  Heights Pts Pos Part Local crd smul 1b1c64fe724f: P2 M Ground Theory Heights  Heights Pts Pos Part Local crd smul 1b1c64fe724f
-- statement:
--   The P2 M Ground Theory Heights  Heights Pts Pos Part Local crd smul 1b1c64fe724f construction uses the P2 M Ground Theory Heights  Heights Pts Pos Part Local crd smul 1b1c64fe724f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PPtsPosPartLocal.lean#L41-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PPtsPosPartLocal.lean#L41-L43

import Mathlib
import Definitions.hex_cb.hex_ff.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeF
import Definitions.hex_3f.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StPtsPosPartLocal
import Definitions.hex_02.hex_8e.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PPtsPosPartLocal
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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MeasureTheory Filter Topology ReciprocityTheory.ChartRestriction.G.Geo
open GroundTheory.Heights₂.Heights.PtsPosPartLocal
set_option linter.unusedSectionVars false
variable {K : Type*} [Fintype K] [DecidableEq K] {ι : K → Type*} [∀ k, Fintype (ι k)] {e : ℕ}
variable {Ψ : (((k : K) → ι k) → ℂ) →ₗ[ℂ] (Fin (e + 1) → ℂ)}

theorem P2M_GroundTheory_Heights__Heights_PtsPosPartLocal_crd_smul_1b1c64fe724f {t : ℂ} (ht : t ≠ 0) (w : ((k : K) → ι k) → ℂ) : crd Ψ (t • w) = crd Ψ w := by sorry

alias «GroundTheory».«Heights₂».«Heights».«PtsPosPartLocal».«crd_smul» := P2M_GroundTheory_Heights__Heights_PtsPosPartLocal_crd_smul_1b1c64fe724f
