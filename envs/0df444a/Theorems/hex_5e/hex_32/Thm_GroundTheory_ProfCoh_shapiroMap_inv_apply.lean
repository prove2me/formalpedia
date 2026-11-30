-- Prove2me | Theorems.hex_5e.hex_32.Thm_GroundTheory_ProfCoh_shapiroMap_inv_apply
-- name    : GroundTheory.ProfCoh.shapiroMap_inv_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T21:34:30.83347+00:00
-- url     : https://prove2.me/theorems/5e32d14a-960e-51ad-9da3-20c84790ceb6
-- title:
--   Prof Coh: shapiro Map inv apply
-- statement:
--   The Prof Coh construction uses the shapiro Map inv apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CupProducts/Projection.lean#L145-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CupProducts/Projection.lean#L145-L147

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

theorem GroundTheory.ProfCoh.shapiroMap_inv_apply {C : Rep.{u} k (U : Subgroup G)} [IsDiscreteRep C] (m : ℕ)
    (w : cohomology C m) : shapiroMap U C m (inv (shapiroMap U C m) w) = w := by sorry
