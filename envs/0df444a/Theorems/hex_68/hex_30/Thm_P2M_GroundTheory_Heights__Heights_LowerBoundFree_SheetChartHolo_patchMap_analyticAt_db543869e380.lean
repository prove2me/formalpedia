-- Prove2me | Theorems.hex_68.hex_30.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_SheetChartHolo_patchMap_analyticAt_db543869e380
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_SheetChartHolo_patchMap_analyticAt_db543869e380
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T14:53:40.122409+00:00
-- url     : https://prove2.me/theorems/68309735-d763-47c6-b054-faf9d73f9738
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Sheet Chart Holo patch Map analytic At db543869e380: P2 M Ground Theory Heights  Heights Lower Bound Free Sheet Chart Holo patch Map analytic At db
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Sheet Chart Holo patch Map analytic At db543869e380 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Sheet Chart Holo patch Map analytic At db543869e380 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PSheetChartHolo.lean#L71-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PSheetChartHolo.lean#L71-L98

import Mathlib
import Definitions.hex_ab.hex_26.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsSheetChartHolo
import Definitions.hex_24.hex_a6.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PSheetChartHolo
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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial MeasureTheory ReciprocityTheory.ChartRestriction.G.Geo Filter Topology
open GroundTheory.Heights₂.Heights.Regular (RegChartData)
open ReciprocityTheory.AnForm.A (coordDiv)
open ReciprocityTheory.AnForm.M (IsCompatChart)
open GroundTheory.Heights₂.Heights.LowerBoundFree.SheetChartHolo
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_SheetChartHolo_patchMap_analyticAt_db543869e380 {P : Ideal (MRing ι)} {n : ℕ} (M : CxModel P n)
    (Q : (((k : K) → ι k) → ℂ) →ₗ[ℂ] (Fin (n + 1) → ℂ))
    (ψ : OpenPartialHomeomorph M.Xc (Fin n → ℂ)) (hψ : IsCompatChart M.atlas ψ) (U : Set M.Xc)
    (s : M.Xc → (Σ k, ι k) → ℂ) (hsh : ∀ p, M.atlas.HoloOn U fun y => s y p) {ξ : Fin n → ℂ}
    (hξ : ξ ∈ ψ.target) (hU : ψ.symm ξ ∈ U) (h0 : Q (segre (s (ψ.symm ξ))) 0 ≠ 0) :
    AnalyticAt ℂ (patchMap Q ψ s) ξ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«SheetChartHolo».«patchMap_analyticAt» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_SheetChartHolo_patchMap_analyticAt_db543869e380
