-- Prove2me | Theorems.hex_9a.hex_ff.Thm_GroundTheory_ProfCoh_IsPrimePowGenerator_eq_zero_of_pow_nsmul
-- name    : GroundTheory.ProfCoh.IsPrimePowGenerator.eq_zero_of_pow_nsmul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T09:50:56.948917+00:00
-- url     : https://prove2.me/theorems/9affb688-cd37-5c0c-af66-381191b92d86
-- title:
--   Is Prime Pow Generator: eq zero of pow nsmul
-- statement:
--   The Is Prime Pow Generator construction uses the eq zero of pow nsmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/HighProcyclic.lean#L302-L346
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/HighProcyclic.lean#L302-L346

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

theorem GroundTheory.ProfCoh.IsPrimePowGenerator.eq_zero_of_pow_nsmul (hℓ : ℓ.Prime) (hσ : IsPrimePowGenerator ℓ σ)
    (A : Rep.{u} k G) [IsDiscreteRep A] (hA : IsAddTorsion A) {p : ℕ} (hp : 2 ≤ p)
    (x : cohomology A p) {n : ℕ} (hx : ℓ ^ n • x = 0) : x = 0 := by sorry
