-- Prove2me | Theorems.hex_7b.hex_5a.Thm_GroundTheory_ProfCoh_nonempty_algHom_infinitePlace_completion
-- name    : GroundTheory.ProfCoh.nonempty_algHom_infinitePlace_completion
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T09:39:53.388398+00:00
-- url     : https://prove2.me/theorems/7b5ae7fd-0b94-53cc-95cf-7c0de8bd9da5
-- title:
--   Prof Coh: nonempty alg Hom infinite Place completion
-- statement:
--   The Prof Coh construction uses the nonempty alg Hom infinite Place completion property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/LocalMaps.lean#L211-L213
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/LocalMaps.lean#L211-L213

import Mathlib
import Definitions.hex_7c.hex_b2.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_InnerConj
import Definitions.hex_d1.hex_6a.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_IsUnramifiedOutsideIffLeMaxUnramifiedOutside
import Definitions.hex_98.hex_87.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_LocalMaps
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
open CategoryTheory
universe u
open NumberField IsDedekindDomain
variable {K Ω Kv Ωv : Type u} [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsGalois K Ω]
  [Field Kv] [Field Ωv] [Algebra K Kv] [Algebra Kv Ωv] [Algebra K Ωv] [IsScalarTower K Kv Ωv]
omit [NumberField K] [IsGalois K Ω]

theorem GroundTheory.ProfCoh.nonempty_algHom_infinitePlace_completion [IsSepClosure K Ω] (v : InfinitePlace K) :
    Nonempty (Ω →ₐ[K] AlgebraicClosure v.Completion) := by sorry
