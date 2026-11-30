-- Prove2me | Theorems.hex_5d.hex_fc.Thm_GroundTheory_ProfCoh_inv_shapiroMap_apply
-- name    : GroundTheory.ProfCoh.inv_shapiroMap_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T21:34:29.482501+00:00
-- url     : https://prove2.me/theorems/5dfc8e81-137b-5307-b80a-b9dc2147ec6e
-- title:
--   Prof Coh: inv shapiro Map apply
-- statement:
--   The Prof Coh construction uses the inv shapiro Map apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CupProducts/Projection.lean#L149-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CupProducts/Projection.lean#L149-L152

import Mathlib
import Definitions.hex_de.hex_e1.Def_GroundTheory_ProfiniteCohomology_CupProducts_Functoriality
import Definitions.hex_b1.hex_ca.Def_GroundTheory_ProfiniteCohomology_Shapiro
import Definitions.hex_28.hex_a0.Def_GroundTheory_ProfiniteCohomology_CupProducts_Projection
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
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory MonoidalCategory TensorProduct
universe u
variable {k G : Type u} [CommRing k] [Group G]
variable [TopologicalSpace G] [IsTopologicalGroup G]
variable [CompactSpace G] (U : OpenSubgroup G) {A B : Rep.{u} k G} [IsDiscreteRep A]
  [IsDiscreteRep B] {p q n : ℕ}

theorem GroundTheory.ProfCoh.inv_shapiroMap_apply {C : Rep.{u} k (U : Subgroup G)} [IsDiscreteRep C] (m : ℕ)
    (w : cohomology (Rep.coind (U : Subgroup G).subtype C) m) :
    inv (shapiroMap U C m) (shapiroMap U C m w) = w := by sorry
