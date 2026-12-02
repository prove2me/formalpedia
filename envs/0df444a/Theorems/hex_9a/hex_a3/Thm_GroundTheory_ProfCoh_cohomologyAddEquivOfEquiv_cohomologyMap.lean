-- Prove2me | Theorems.hex_9a.hex_a3.Thm_GroundTheory_ProfCoh_cohomologyAddEquivOfEquiv_cohomologyMap
-- name    : GroundTheory.ProfCoh.cohomologyAddEquivOfEquiv_cohomologyMap
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T10:24:09.543874+00:00
-- url     : https://prove2.me/theorems/9aa32371-a1a6-5fcd-8ef6-46e84616772e
-- title:
--   Prof Coh: cohomology Add Equiv Of Equiv cohomology Map
-- statement:
--   The Prof Coh construction uses the cohomology Add Equiv Of Equiv cohomology Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalEulerCharacteristic/Scalars.lean#L158-L167
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalEulerCharacteristic/Scalars.lean#L158-L167

import Mathlib
import Definitions.hex_00.hex_dc.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_ConjAction
import Definitions.hex_84.hex_22.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_Scalars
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
open CategoryTheory groupCohomology
universe u
variable {k k' G : Type u} [CommRing k] [CommRing k'] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {A : Rep.{u} k G} {A' : Rep.{u} k' G} [IsDiscreteRep A]
  [IsDiscreteRep A'] (e : A ≃+ A') (he : ∀ (g : G) (a : A), e (A.ρ g a) = A'.ρ g (e a))

theorem GroundTheory.ProfCoh.cohomologyAddEquivOfEquiv_cohomologyMap {B : Rep.{u} k G} {B' : Rep.{u} k' G}
    [IsDiscreteRep B] [IsDiscreteRep B'] (eB : B ≃+ B')
    (heB : ∀ (g : G) (b : B), eB (B.ρ g b) = B'.ρ g (eB b))
    (f : A ⟶ B) (f' : A' ⟶ B') (hf : ∀ a : A, eB (f.hom a) = f'.hom (e a)) (n : ℕ)
    (x : cohomology A n) :
    cohomologyAddEquivOfEquiv eB heB n ((cohomologyMap f n).hom x) =
      (cohomologyMap f' n).hom (cohomologyAddEquivOfEquiv e he n x) := by sorry
