-- Prove2me | Theorems.hex_7a.hex_58.Thm_GroundTheory_ProfCoh_exists_eq_comp_of_normal
-- name    : GroundTheory.ProfCoh.exists_eq_comp_of_normal
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T09:39:56.787157+00:00
-- url     : https://prove2.me/theorems/7a5891b0-f815-59eb-bd40-0e156eaf5d9c
-- title:
--   Prof Coh: exists eq comp of normal
-- statement:
--   The Prof Coh construction uses the exists eq comp of normal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/LocalMaps.lean#L69-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/LocalMaps.lean#L69-L75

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
variable {K E Kv Ωv : Type u} [Field K] [Field E] [Field Kv] [Field Ωv] [Algebra K E]
  [Algebra K Kv] [Algebra Kv Ωv] [Algebra K Ωv] [IsScalarTower K Kv Ωv]

theorem GroundTheory.ProfCoh.exists_eq_comp_of_normal [Normal K E] (ι ι' : E →ₐ[K] Ωv) :
    ∃ g : Gal(E/K), ι' = ι.comp (g : E →ₐ[K] E) := by sorry
