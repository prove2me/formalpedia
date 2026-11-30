-- Prove2me | Theorems.hex_7e.hex_d7.Thm_ReciprocityTheory_Coh_bij_H_of_bij
-- name    : ReciprocityTheory.Coh.bij_H_of_bij
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-25T10:51:27.650127+00:00
-- url     : https://prove2.me/theorems/7ed79075-fd7b-44c9-975f-1db56e49c181
-- title:
--   Coh: bij H of bij
-- statement:
--   The Coh construction uses the bij H of bij property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/GroupCohomology/LocaliseA.lean#L16-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/GroupCohomology/LocaliseA.lean#L16-L42

import Definitions.hex_72.hex_ec.Def_ReciprocityTheory_GroupCohomology_TransgressionStatement
import Definitions.hex_52.hex_e7.Def_ReciprocityTheory_GroupCohomology_DEqZeroOfMemB
import Definitions.hex_0a.hex_b5.Def_ReciprocityTheory_GroupCohomology_LocaliseA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.Coh
open Cx Function
universe u
variable {R : Type u} [CommRing R] {A B : Cx R}

theorem ReciprocityTheory.Coh.bij_H_of_bij (t : R) (ht : ∀ n, Bijective fun x : B.X n => t • x) (n : ℕ) :
    Bijective (algebraMap R (Module.End R (B.H n)) t) := by sorry
