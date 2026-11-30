-- Prove2me | Theorems.hex_b6.hex_1a.Thm_GroundTheory_BlockD_posIdele_mul
-- name    : GroundTheory.BlockD.posIdele_mul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T03:45:19.523976+00:00
-- url     : https://prove2.me/theorems/b61a3a06-dc7a-5fc0-a843-0aafcf5e22f3
-- title:
--   Block D: pos Idele mul
-- statement:
--   The Block D construction uses the pos Idele mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/IdeleRoots/ClassicalIdeles/ExistsPosBoundsOfIsCompact.lean#L79-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/IdeleRoots/ClassicalIdeles/ExistsPosBoundsOfIsCompact.lean#L79-L84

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

theorem GroundTheory.BlockD.posIdele_mul {ρ ρ' : ℝ} (hρ : 0 < ρ) (hρ' : 0 < ρ') :
    (posIdele ρ hρ : IdeleGroup K) * posIdele ρ' hρ' = posIdele (ρ * ρ') (mul_pos hρ hρ') := by sorry
