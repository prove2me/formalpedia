-- Prove2me | Theorems.hex_c4.hex_a8.Thm_GroundTheory_Global_orbitPoint_eq_of_mem
-- name    : GroundTheory.Global.orbitPoint_eq_of_mem
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T07:58:18.905857+00:00
-- url     : https://prove2.me/theorems/c4a80dd1-b091-481b-9225-c76ad6ddb97c
-- title:
--   Global: orbit Point eq of mem
-- statement:
--   The Global construction uses the orbit Point eq of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/HerbrandQuotients/Permutation.lean#L25-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/HerbrandQuotients/Permutation.lean#L25-L27

import Mathlib
import Definitions.hex_8d.hex_5b.Def_GroundTheory_TateCohomology_HerbrandAbstract
import Definitions.hex_43.hex_67.Def_GroundTheory_GlobalFields_HerbrandQuotients_Cyclic
import Definitions.hex_87.hex_bb.Def_GroundTheory_GlobalFields_HerbrandQuotients_Permutation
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
open GroundTheory.GroupCoh MulAction
variable (G : Type*) {X : Type*} [Group G] [MulAction G X]
variable {G}

theorem GroundTheory.Global.orbitPoint_eq_of_mem {x y : X} (h : y ∈ orbit G x) : orbitPoint G y = orbitPoint G x := by sorry
