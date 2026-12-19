-- Prove2me | Theorems.hex_a5.hex_dd.Thm_GroundTheory_ProfCoh_exact_comp_symm_addEquiv
-- name    : GroundTheory.ProfCoh.exact_comp_symm_addEquiv
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-19T00:06:36.039826+00:00
-- url     : https://prove2.me/theorems/a5ddc232-cdbc-50a1-a45b-128488527db6
-- title:
--   Prof Coh: exact comp symm add Equiv
-- statement:
--   The Prof Coh construction uses the exact comp symm add Equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoitouTate/Abstract.lean#L37-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoitouTate/Abstract.lean#L37-L44

import Mathlib
import Definitions.hex_29.hex_2e.Def_GroundTheory_ProfiniteCohomology_PoitouTate_PtCompactDualMapEqZeroOfPtCompactToGlobalEqZero
import Definitions.hex_ac.hex_dd.Def_GroundTheory_ProfiniteCohomology_PoitouTate_Abstract
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory MonoidalCategory
universe u
attribute [local instance 2000] Rep.hV2
variable {A B X Y C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup X] [AddCommGroup Y]
  [AddCommGroup C]
omit [AddCommGroup C]

theorem GroundTheory.ProfCoh.exact_comp_symm_addEquiv {c : X → C} {β : C → A} (hcβ : Function.Exact c β) (e : X ≃+ Y) :
    Function.Exact (c ∘ e.symm) β := by sorry
