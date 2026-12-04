-- Prove2me | Theorems.hex_9e.hex_4f.Thm_GroundTheory_ProfCoh_isIsoModCoprime_cohomologyMap_f
-- name    : GroundTheory.ProfCoh.isIsoModCoprime_cohomologyMap_f
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T09:43:15.058662+00:00
-- url     : https://prove2.me/theorems/9e4f1b8d-9b95-55a8-92dc-43768198d31d
-- title:
--   Prof Coh: is Iso Mod Coprime cohomology Map f
-- statement:
--   The Prof Coh construction uses the is Iso Mod Coprime cohomology Map f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/HighInfl.lean#L98-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/HighInfl.lean#L98-L108

import Definitions.hex_01.hex_80.Def_GroundTheory_ProfiniteCohomology_ContinuousCochains_LongExactSequence
import Definitions.hex_fd.hex_36.Def_GroundTheory_ProfiniteCohomology_CohomologicalDimension_SubsingletonCohomologyOfPrimaryOfFinite
import Definitions.hex_c9.hex_94.Def_GroundTheory_ProfiniteCohomology_KummerBasic
import Definitions.hex_69.hex_f3.Def_GroundTheory_ProfiniteCohomology_GaloisCohomology_UnitsInflationCochainsFHomApply
import Definitions.hex_57.hex_27.Def_GroundTheory_ProfiniteCohomology_GaloisCohomology_IsZeroGroupCohomologyQuotientToInvariantsGalAdd
import Mathlib
import Definitions.hex_b9.hex_68.Def_GroundTheory_ProfiniteCohomology_InflationRestriction
import Definitions.hex_5e.hex_33.Def_GroundTheory_ProfiniteCohomology_CohomologyFunctoriality_Naturality
import Definitions.hex_04.hex_1f.Def_GroundTheory_ProfiniteCohomology_CupProducts
import Definitions.hex_28.hex_a0.Def_GroundTheory_ProfiniteCohomology_CupProducts_Projection
import Definitions.hex_6f.hex_c1.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_HighInfl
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
variable {S : ShortComplex (Rep.{u} k G)} [IsDiscreteRep S.X₁] [IsDiscreteRep S.X₂] [IsDiscreteRep S.X₃]

theorem GroundTheory.ProfCoh.isIsoModCoprime_cohomologyMap_f (hS : S.ShortExact) (ℓ : ℕ)
    (h3 : ∀ i (y : cohomology S.X₃ i), ∃ m : ℕ, m.Coprime ℓ ∧ m • y = 0) (i j : ℕ) (hij : i + 1 = j) :
    IsIsoModCoprime ℓ (cohomologyMap S.f j).hom.toAddMonoidHom := by sorry
