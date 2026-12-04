-- Prove2me | Theorems.hex_d6.hex_10.Thm_GroundTheory_ProfCoh_divAbove_algebraMap
-- name    : GroundTheory.ProfCoh.divAbove_algebraMap
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T12:53:10.058326+00:00
-- url     : https://prove2.me/theorems/d61015e8-1fcd-550a-865b-da6d14e925a2
-- title:
--   Prof Coh: div Above algebra Map
-- statement:
--   The Prof Coh construction uses the div Above algebra Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/SDivisor.lean#L385-L401
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/SDivisor.lean#L385-L401

import Mathlib
import Definitions.hex_01.hex_56.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_SUnits
import Definitions.hex_de.hex_c5.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_SPicDefs
import Definitions.hex_d6.hex_20.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_ValuationTransport
import Definitions.hex_db.hex_c6.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_SDivisor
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
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped Pointwise
universe u
variable {F Ω : Type u} [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsGalois F Ω]
variable (S : Set (HeightOneSpectrum (𝓞 F)))

theorem GroundTheory.ProfCoh.divAbove_algebraMap (a : Fˣ) :
    divAbove S (Additive.ofMul ⟨_, map_algebraMap_mem_sInvariantSubgroup (Ω := Ω) S a⟩) =
      divS S (Additive.ofMul a) := by sorry
