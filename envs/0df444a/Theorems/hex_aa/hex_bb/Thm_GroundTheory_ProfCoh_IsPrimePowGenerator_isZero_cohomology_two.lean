-- Prove2me | Theorems.hex_aa.hex_bb.Thm_GroundTheory_ProfCoh_IsPrimePowGenerator_isZero_cohomology_two
-- name    : GroundTheory.ProfCoh.IsPrimePowGenerator.isZero_cohomology_two
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T11:59:00.808478+00:00
-- url     : https://prove2.me/theorems/aabbeadf-c129-5981-a797-bcb10acc8167
-- title:
--   Is Prime Pow Generator: is Zero cohomology two
-- statement:
--   The Is Prime Pow Generator construction uses the is Zero cohomology two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/HighProcyclic.lean#L273-L289
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/HighProcyclic.lean#L273-L289

import Mathlib
import Definitions.hex_a2.hex_78.Def_GroundTheory_ProfiniteCohomology_Procyclic
import Definitions.hex_fd.hex_36.Def_GroundTheory_ProfiniteCohomology_CohomologicalDimension_SubsingletonCohomologyOfPrimaryOfFinite
import Definitions.hex_cf.hex_a7.Def_GroundTheory_ProfiniteCohomology_GaloisCohomology_Kummer
import Definitions.hex_5a.hex_22.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_HighProcyclic
import Theorems.hex_56.hex_af.Thm_GroundTheory_ProfCoh_IsZHatGenerator_isZero_cohomology_two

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
open CategoryTheory Limits
universe u
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] {ℓ : ℕ} {σ : G}

theorem GroundTheory.ProfCoh.IsPrimePowGenerator.isZero_cohomology_two (hℓ : ℓ.Prime) (hσ : IsPrimePowGenerator ℓ σ)
    (A : Rep.{u} k G) [IsDiscreteRep A] (hA : ∀ a : A, ∃ e : ℕ, ℓ ^ e • a = 0) :
    IsZero (cohomology A 2) := by sorry
