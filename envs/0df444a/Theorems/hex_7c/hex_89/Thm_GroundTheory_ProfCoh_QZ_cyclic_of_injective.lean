-- Prove2me | Theorems.hex_7c.hex_89.Thm_GroundTheory_ProfCoh_QZ_cyclic_of_injective
-- name    : GroundTheory.ProfCoh.QZ.cyclic_of_injective
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T03:50:33.177004+00:00
-- url     : https://prove2.me/theorems/7c899320-feba-5628-bea6-3f628d951dff
-- title:
--   QZ: cyclic of injective
-- statement:
--   The QZ construction uses the cyclic of injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/ClassFormations/Finite.lean#L15-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/ClassFormations/Finite.lean#L15-L25

import Mathlib
import Definitions.hex_5a.hex_85.Def_GroundTheory_ProfiniteCohomology_ClassFormations_Quotient
import Definitions.hex_f0.hex_6e.Def_GroundTheory_ProfiniteCohomology_ContinuousCochains_Functoriality
import Definitions.hex_52.hex_94.Def_GroundTheory_ProfiniteCohomology_InflationRestriction_Higher
import Definitions.hex_30.hex_b5.Def_GroundTheory_ProfiniteCohomology_ClassFormations_Finite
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
open GroundTheory.ProfCoh.QZ

theorem GroundTheory.ProfCoh.QZ.cyclic_of_injective {X Y : Type*} [AddCommGroup X] [AddCommGroup Y] (Φ : X →+ Y)
    (hΦ : Function.Injective Φ) (inv : Y →+ QZ) (hinv : Function.Injective inv) {n : ℕ}
    (hn : 0 < n) (hker : ∀ x, n • inv (Φ x) = 0) (e : X) (he : inv (Φ e) = mk (1 / n)) :
    addOrderOf e = n ∧ ∀ x, ∃ m : ℤ, x = m • e := by sorry
