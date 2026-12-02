-- Prove2me | Theorems.hex_c8.hex_fe.Thm_GroundTheory_ProfCoh_cohomologyAddEquivOfEquiv_cohomologyRes
-- name    : GroundTheory.ProfCoh.cohomologyAddEquivOfEquiv_cohomologyRes
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T10:24:11.933963+00:00
-- url     : https://prove2.me/theorems/c8fe072f-cfad-543a-8b5e-dd185cc67d15
-- title:
--   Prof Coh: cohomology Add Equiv Of Equiv cohomology Res
-- statement:
--   The Prof Coh construction uses the cohomology Add Equiv Of Equiv cohomology Res property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalEulerCharacteristic/Scalars.lean#L149-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalEulerCharacteristic/Scalars.lean#L149-L156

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

theorem GroundTheory.ProfCoh.cohomologyAddEquivOfEquiv_cohomologyRes (S : Subgroup G) (n : ℕ) (x : cohomology A n) :
    cohomologyAddEquivOfEquiv (A := Rep.res S.subtype A) (A' := Rep.res S.subtype A') e
        (fun s a => he s a) n ((cohomologyRes A S n).hom x) =
      (cohomologyRes A' S n).hom (cohomologyAddEquivOfEquiv e he n x) := by sorry
