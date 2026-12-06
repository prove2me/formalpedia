-- Prove2me | Theorems.hex_63.hex_ae.Thm_GlobalTheory_analyticAt_of_differentiableOn_fin_one
-- name    : GlobalTheory.analyticAt_of_differentiableOn_fin_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:08:41.323544+00:00
-- url     : https://prove2.me/theorems/63aeb365-432d-5954-ab3d-7efedefde613
-- title:
--   Global Theory: analytic At of differentiable On fin one
-- statement:
--   The Global Theory construction uses the analytic At of differentiable On fin one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MeromorphicSectionLocalOrder.lean#L14-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MeromorphicSectionLocalOrder.lean#L14-L27

import Mathlib
import Definitions.hex_14.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMemChart
import Definitions.hex_8d.hex_a6.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IsPotentialPullbackStatement
import Definitions.hex_19.hex_fa.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Partition
import Definitions.hex_02.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeromorphicSectionLocalOrder
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.CxPts GlobalTheory.VB
open GlobalTheory
open ReciprocityTheory.AnForm.M

theorem GlobalTheory.analyticAt_of_differentiableOn_fin_one {u : (Fin 1 → ℂ) → ℂ} {t : Set (Fin 1 → ℂ)}
    (ht : IsOpen t) (hu : DifferentiableOn ℂ u t) {v : Fin 1 → ℂ} (hv : v ∈ t) :
    AnalyticAt ℂ u v := by sorry
