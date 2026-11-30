-- Prove2me | Theorems.hex_a8.hex_6e.Thm_GroundTheory_BlockD_det_diagUnits_two
-- name    : GroundTheory.BlockD.det_diagUnits_two
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T03:45:37.14014+00:00
-- url     : https://prove2.me/theorems/a86ef4b5-c597-5237-ac06-6e8be55907df
-- title:
--   Block D: det diag Units two
-- statement:
--   The Block D construction uses the det diag Units two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/IdeleRoots/ClassicalIdeles/ExistsPosBoundsOfIsCompact.lean#L69-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/IdeleRoots/ClassicalIdeles/ExistsPosBoundsOfIsCompact.lean#L69-L72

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
variable {K : Type*} [Field K] [NumberField K]

theorem GroundTheory.BlockD.det_diagUnits_two (f : Fin 2 → IdeleGroup K) :
    AdelicGLn.det K 2 (diagUnits 2 f) = f 0 * f 1 := by sorry
