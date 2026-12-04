-- Prove2me | Theorems.hex_7e.hex_e5.Thm_GroundTheory_ProfCoh_placeProj_comp_infiniteShapiroIso
-- name    : GroundTheory.ProfCoh.placeProj_comp_infiniteShapiroIso
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T09:48:38.647473+00:00
-- url     : https://prove2.me/theorems/7ee5e542-8e43-5eca-9a98-6ec4b4f027ed
-- title:
--   Prof Coh: place Proj comp infinite Shapiro Iso
-- statement:
--   The Prof Coh construction uses the place Proj comp infinite Shapiro Iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/IdeleLimits/Components.lean#L132-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/IdeleLimits/Components.lean#L132-L141

import Mathlib
import Definitions.hex_43.hex_74.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleLimits_LocalTransition
import Definitions.hex_29.hex_a5.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleLimits_Components
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory NumberField IntermediateField IsDedekindDomain GroundTheory.Global
  GroundTheory.Global.AdeleBaseChange FiniteSubfield IdeleLimit SemiLocal GroundTheory.Global.IdeleGroup
open scoped Pointwise NumberField.LiesOver NumberField.AdeleRing
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
set_option synthInstance.maxHeartbeats 200000
variable {K F : FiniteSubfield} [Fact (K ≤ F)] [F.1.fixingSubgroup.Normal]
variable {v : InfinitePlace K.1} (w : v.placesOver F.1)
set_option maxHeartbeats 2000000

theorem GroundTheory.ProfCoh.placeProj_comp_infiniteShapiroIso (n : ℕ) :
    cohomologyMap (infiniteProjAboveRep (K := K.1) (L := F.1) v) n ≫ (infiniteShapiroIso v w n).hom =
      infiniteComponent w n := by sorry
