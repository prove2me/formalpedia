-- Prove2me | Theorems.hex_9f.hex_ad.Thm_GroundTheory_Global_forall_mem_zpowers_exists_pow_eq
-- name    : GroundTheory.Global.forall_mem_zpowers_exists_pow_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T14:53:06.642823+00:00
-- url     : https://prove2.me/theorems/9fade0c1-5988-58b5-8fe2-79a35055bc29
-- title:
--   Global: forall mem zpowers exists pow eq
-- statement:
--   The Global construction uses the forall mem zpowers exists pow eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ExistenceTheorem/LocalPowers.lean#L39-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ExistenceTheorem/LocalPowers.lean#L39-L46

import Mathlib
import Definitions.hex_03.hex_b5.Def_GroundTheory_GlobalFields_SplittingFromInequality
import Definitions.hex_0e.hex_3c.Def_GroundTheory_GlobalFields_IdeleGroups_SIdeleGroups
import Definitions.hex_de.hex_22.Def_GroundTheory_GlobalFields_KummerTheory_SplittingKummer
import Definitions.hex_c5.hex_72.Def_GroundTheory_GlobalFields_KummerTheory_Unramified
import Definitions.hex_f4.hex_c5.Def_GroundTheory_GlobalFields_ExistenceTheorem_LocalPowers
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open NumberField IsDedekindDomain IntermediateField GroundTheory.ProfCoh
open IdeleNorm SemiLocal
open scoped NumberField.LiesOver
noncomputable section
variable {K : Type*} [Field K] {n : ℕ} [NeZero n]
omit [NeZero n]

theorem GroundTheory.Global.forall_mem_zpowers_exists_pow_eq {F : Type*} [Field F] [Algebra K F] {y : Kˣ}
    (h : ∃ x : F, x ^ n = algebraMap K F (y : K)) :
    ∀ a ∈ Subgroup.zpowers y, ∃ x : F, x ^ n = algebraMap K F (a : K) := by sorry
