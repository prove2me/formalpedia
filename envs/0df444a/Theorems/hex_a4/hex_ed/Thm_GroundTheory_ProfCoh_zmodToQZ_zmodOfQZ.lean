-- Prove2me | Theorems.hex_a4.hex_ed.Thm_GroundTheory_ProfCoh_zmodToQZ_zmodOfQZ
-- name    : GroundTheory.ProfCoh.zmodToQZ_zmodOfQZ
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:45:09.914914+00:00
-- url     : https://prove2.me/theorems/a4ed4e6a-3a1c-5ef5-8dba-1a97df5c8eb5
-- title:
--   Prof Coh: zmod To QZ zmod Of QZ
-- statement:
--   The Prof Coh construction uses the zmod To QZ zmod Of QZ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoincareDuality/Torsion.lean#L66-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoincareDuality/Torsion.lean#L66-L68

import Mathlib
import Definitions.hex_07.hex_64.Def_GroundTheory_ProfiniteCohomology_TorsionDualFinite
import Definitions.hex_22.hex_eb.Def_GroundTheory_ProfiniteCohomology_ClassFormations_IsIsoCohomologyMapAlongResSubgroupOfHom
import Definitions.hex_ec.hex_0f.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_Torsion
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
open Function
variable {n : ℕ}
variable [NeZero n]
variable {A : Type*} [AddCommGroup A]

theorem GroundTheory.ProfCoh.zmodToQZ_zmodOfQZ (f : A →+ QZ) (hf : ∀ a, n • f a = 0) (a : A) :
    zmodToQZ n (zmodOfQZ f hf a) = f a := by sorry
