-- Prove2me | Theorems.hex_8a.hex_49.Thm_GroundTheory_ProfCoh_bijective_cohomologyMapAlong_of_mulEquiv
-- name    : GroundTheory.ProfCoh.bijective_cohomologyMapAlong_of_mulEquiv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T16:25:30.020438+00:00
-- url     : https://prove2.me/theorems/8a4909fc-14e6-5af9-9b8b-729ee8add394
-- title:
--   Prof Coh: bijective cohomology Map Along of mul Equiv
-- statement:
--   The Prof Coh construction uses the bijective cohomology Map Along of mul Equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoincareDuality.lean#L20-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoincareDuality.lean#L20-L39

import Mathlib
import Definitions.hex_b7.hex_33.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_Devissage
import Definitions.hex_7c.hex_56.Def_GroundTheory_ProfiniteCohomology_PoincareDuality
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
open CategoryTheory MonoidalCategory
universe u
attribute [local instance 2000] Rep.hV2
variable {k G H : Type u} [CommRing k] [Group G] [Group H] [TopologicalSpace G]
  [TopologicalSpace H] [IsTopologicalGroup G] [IsTopologicalGroup H]

theorem GroundTheory.ProfCoh.bijective_cohomologyMapAlong_of_mulEquiv (e : H ≃* G) (he : Continuous e.toMonoidHom)
    (he' : Continuous e.symm.toMonoidHom) {A : Rep.{u} k G} {B : Rep.{u} k H} [IsDiscreteRep A]
    [IsDiscreteRep B] (f : Rep.res e.toMonoidHom A ⟶ B) (g : Rep.res e.symm.toMonoidHom B ⟶ A)
    (hgf : ∀ a : A, g.hom (f.hom a) = a) (hfg : ∀ b : B, f.hom (g.hom b) = b) (n : ℕ) :
    Function.Bijective (cohomologyMapAlong e.toMonoidHom he f n).hom := by sorry
