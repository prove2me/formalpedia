-- Prove2me | Theorems.hex_90.hex_e3.Thm_LateralTheory_E_LeafGlueDimPf_dim_le_of_cover
-- name    : LateralTheory.E.LeafGlueDimPf.dim_le_of_cover
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T22:38:02.085496+00:00
-- url     : https://prove2.me/theorems/90e308b0-41a2-4038-a6d4-90f1a848c5e5
-- title:
--   Leaf Glue Dim Pf: dim le of cover
-- statement:
--   The Leaf Glue Dim Pf construction uses the dim le of cover property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafGlueDimPf.lean#L8-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafGlueDimPf.lean#L8-L29

import Definitions.hex_0a.hex_2c.Def_Development_EtaleCohomology_EtaleSheaves_LeafGlueProperPf
import Definitions.hex_0d.hex_09.Def_Development_EtaleCohomology_EtaleSheaves_LeafGlueDimPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite LateralTheory.E.E4 Order TopologicalSpace Topology
open LateralTheory LateralTheory.E LateralTheory.E.LeafGlueDimPf

theorem LateralTheory.E.LeafGlueDimPf.dim_le_of_cover {X U V : Type*} [TopologicalSpace X] [TopologicalSpace U] [TopologicalSpace V]
    (f : U → X) (g : V → X) (hf : IsOpenEmbedding f) (hg : IsOpenEmbedding g)
    (hc : Set.range f ∪ Set.range g = Set.univ) :
    topologicalKrullDim X ≤ max (topologicalKrullDim U) (topologicalKrullDim V) := by sorry
