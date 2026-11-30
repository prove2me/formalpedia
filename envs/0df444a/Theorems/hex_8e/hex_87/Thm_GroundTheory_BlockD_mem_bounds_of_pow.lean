-- Prove2me | Theorems.hex_8e.hex_87.Thm_GroundTheory_BlockD_mem_bounds_of_pow
-- name    : GroundTheory.BlockD.mem_bounds_of_pow
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T03:45:18.603726+00:00
-- url     : https://prove2.me/theorems/8e8769b8-4c0f-54e0-81a0-df23acbdc147
-- title:
--   Block D: mem bounds of pow
-- statement:
--   The Block D construction uses the mem bounds of pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/IdeleRoots/ClassicalIdeles/ExistsPosBoundsOfIsCompact.lean#L31-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/IdeleRoots/ClassicalIdeles/ExistsPosBoundsOfIsCompact.lean#L31-L36

import Mathlib
import Definitions.hex_ee.hex_4a.Def_Formalism_UnipotentAdelicQuotients_SiegelSetsSL2Adelic
import Definitions.hex_75.hex_0d.Def_GroundTheory_AutomorphicForms_ReductionSiegel
import Definitions.hex_39.hex_12.Def_GroundTheory_AutomorphicForms_ReductionSplitting
import Definitions.hex_be.hex_c3.Def_GroundTheory_IdeleRoots_ClassicalIdeles_ExistsPosBoundsOfIsCompact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open NumberField IsDedekindDomain Topology Filter Set Matrix
open scoped NumberField.AdeleRing RestrictedProduct
open GroundTheory.Global GroundTheory.Global.IdeleGroup GroundTheory.Automorphic GroundTheory.Automorphic.Reduction
open GroundTheory GroundTheory.BlockD
noncomputable section

theorem GroundTheory.BlockD.mem_bounds_of_pow {x A B : ℝ} {d : ℕ} (hd : d ≠ 0) (hx : 0 < x) (hA : A ≤ x ^ d)
    (hB : x ^ d ≤ B) : min 1 A ≤ x ∧ x ≤ max 1 B := by sorry
