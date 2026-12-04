-- Prove2me | Theorems.hex_da.hex_ea.Thm_GroundTheory_ProfCoh_IsIsoModCoprime_congr
-- name    : GroundTheory.ProfCoh.IsIsoModCoprime.congr
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:56:00.908225+00:00
-- url     : https://prove2.me/theorems/daead996-327e-52b7-8c03-775737a21650
-- title:
--   Is Iso Mod Coprime: congr
-- statement:
--   The Is Iso Mod Coprime construction uses the congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/HighInfl.lean#L50-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/HighInfl.lean#L50-L52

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
variable {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
open GroundTheory.ProfCoh.IsIsoModCoprime
variable {ℓ : ℕ}

theorem GroundTheory.ProfCoh.IsIsoModCoprime.congr {f g : X →+ Y} (h : IsIsoModCoprime ℓ f) (hfg : ∀ x, f x = g x) : IsIsoModCoprime ℓ g := by sorry
