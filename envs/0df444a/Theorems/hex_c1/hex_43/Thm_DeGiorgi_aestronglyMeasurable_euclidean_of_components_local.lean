-- Prove2me | Theorems.hex_c1.hex_43.Thm_DeGiorgi_aestronglyMeasurable_euclidean_of_components_local
-- name    : DeGiorgi.aestronglyMeasurable_euclidean_of_components_local
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T16:08:37.730673+00:00
-- url     : https://prove2.me/theorems/c1434ce1-dc72-5937-a737-d1b5a2983c84
-- title:
--   De Giorgi: aestrongly Measurable euclidean of components local
-- statement:
--   The De Giorgi construction uses the aestrongly Measurable euclidean of components local property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/BallExtension/RoughInput.lean#L577-L591
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/BallExtension/RoughInput.lean#L577-L591

import Definitions.hex_bf.hex_95.Def_DeGiorgi_BallExtension_Geometry
import Definitions.hex_c0.hex_6c.Def_DeGiorgi_BallExtension_RoughInput
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal RealInnerProductSpace
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
omit [NeZero d]

theorem DeGiorgi.aestronglyMeasurable_euclidean_of_components_local
    {G : E → E}
    (hG_comp : ∀ i : Fin d, AEStronglyMeasurable (fun x => G x i) volume) :
    AEStronglyMeasurable G volume := by sorry
