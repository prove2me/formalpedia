-- Prove2me | Theorems.hex_d0.hex_93.Thm_GroundTheory_PAdicHodge_exists_isRoot_forall_norm_pow_mul_le
-- name    : GroundTheory.PAdicHodge.exists_isRoot_forall_norm_pow_mul_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T01:50:38.692615+00:00
-- url     : https://prove2.me/theorems/d09351c7-c623-4333-9389-990b5214e349
-- title:
--   PAdic Hodge: exists is Root forall norm pow mul le
-- statement:
--   The PAdic Hodge construction uses the exists is Root forall norm pow mul le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExistsIsRootForallNormPowMulLe.lean#L19-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExistsIsRootForallNormPowMulLe.lean#L19-L90

import Mathlib
import Definitions.hex_d7.hex_e6.Def_GroundTheory_PAdicHodge_ExtRobbaRootPoly
import Definitions.hex_62.hex_bb.Def_GroundTheory_PAdicHodge_ExtRobbaUntilt
import Definitions.hex_ec.hex_c7.Def_GroundTheory_PAdicHodge_ExtRobbaNewton
import Definitions.hex_3e.hex_58.Def_GroundTheory_PAdicHodge_ExistsIsRootForallNormPowMulLe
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
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open Polynomial
variable {F : Type*} [NontriviallyNormedField F] [IsUltrametricDist F] [IsAlgClosed F]

theorem GroundTheory.PAdicHodge.exists_isRoot_forall_norm_pow_mul_le {g : F[X]} (hd : 0 < g.natDegree)
    (h0 : g.coeff 0 ≠ 0) :
    ∃ s : F, g.IsRoot s ∧ ∀ j, ‖s‖ ^ j * ‖g.coeff j‖ ≤ ‖g.coeff 0‖ := by sorry
