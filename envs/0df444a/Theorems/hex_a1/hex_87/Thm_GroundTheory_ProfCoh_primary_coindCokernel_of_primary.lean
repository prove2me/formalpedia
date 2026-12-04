-- Prove2me | Theorems.hex_a1.hex_87.Thm_GroundTheory_ProfCoh_primary_coindCokernel_of_primary
-- name    : GroundTheory.ProfCoh.primary_coindCokernel_of_primary
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T09:48:18.286625+00:00
-- url     : https://prove2.me/theorems/a18752ab-5424-59c9-bbd6-ef972dd1e421
-- title:
--   Prof Coh: primary coind Cokernel of primary
-- statement:
--   The Prof Coh construction uses the primary coind Cokernel of primary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/HighProcyclic.lean#L255-L260
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/HighProcyclic.lean#L255-L260

import Mathlib
import Definitions.hex_a2.hex_78.Def_GroundTheory_ProfiniteCohomology_Procyclic
import Definitions.hex_fd.hex_36.Def_GroundTheory_ProfiniteCohomology_CohomologicalDimension_SubsingletonCohomologyOfPrimaryOfFinite
import Definitions.hex_cf.hex_a7.Def_GroundTheory_ProfiniteCohomology_GaloisCohomology_Kummer
import Definitions.hex_5a.hex_22.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_HighProcyclic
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
omit [TotallyDisconnectedSpace G]

theorem GroundTheory.ProfCoh.primary_coindCokernel_of_primary (A : Rep.{u} k G) [IsDiscreteRep A]
    (hA : ∀ a : A, ∃ e : ℕ, ℓ ^ e • a = 0) (x : coindCokernel A) : ∃ e : ℕ, ℓ ^ e • x = 0 := by sorry
