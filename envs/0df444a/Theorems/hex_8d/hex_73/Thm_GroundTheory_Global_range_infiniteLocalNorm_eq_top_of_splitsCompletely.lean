-- Prove2me | Theorems.hex_8d.hex_73.Thm_GroundTheory_Global_range_infiniteLocalNorm_eq_top_of_splitsCompletely
-- name    : GroundTheory.Global.range_infiniteLocalNorm_eq_top_of_splitsCompletely
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T03:51:17.884305+00:00
-- url     : https://prove2.me/theorems/8d73a991-2b93-5cd5-b1bf-6347fcae5a4a
-- title:
--   Global: range infinite Local Norm eq top of splits Completely
-- statement:
--   The Global construction uses the range infinite Local Norm eq top of splits Completely property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ExistenceTheorem/LocalPowers.lean#L19-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ExistenceTheorem/LocalPowers.lean#L19-L29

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
variable {K : Type*} [Field K] [NumberField K] {L : Type*} [Field L] [NumberField L] [Algebra K L]

theorem GroundTheory.Global.range_infiniteLocalNorm_eq_top_of_splitsCompletely (v : InfinitePlace K)
    (h : InfinitePlace.SplitsCompletely L v) : (infiniteLocalNorm L v).range = ⊤ := by sorry
