-- Prove2me | Theorems.hex_73.hex_4c.Thm_GroundTheory_Automorphic_GJGlobal_norm_embPi_le_infNorm
-- name    : GroundTheory.Automorphic.GJGlobal.norm_embPi_le_infNorm
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T09:16:09.64833+00:00
-- url     : https://prove2.me/theorems/734cb86c-d642-599b-9506-c488005907b2
-- title:
--   GJGlobal: norm emb Pi le inf Norm
-- statement:
--   The GJGlobal construction uses the norm emb Pi le inf Norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobalLattice.lean#L127-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobalLattice.lean#L127-L143

import Mathlib
import Definitions.hex_f7.hex_a7.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalDefs
import Definitions.hex_80.hex_b2.Def_GroundTheory_GlobalFields_TateThesis_GlobalZetaFinite
import Definitions.hex_d1.hex_25.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_CuspFormsDecay
import Definitions.hex_b8.hex_e6.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Topology Filter Set
open scoped NumberField.AdeleRing Classical nonZeroDivisors
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GJGlobal
open GroundTheory.Global GJMatrix
variable {K : Type*} [Field K] [NumberField K]
variable {n : ℕ}

theorem GroundTheory.Automorphic.GJGlobal.norm_embPi_le_infNorm (ξ : Matrix (Fin n) (Fin n) K) :
    ‖embPi K (matrixCoordEquiv ξ)‖ ≤ infNorm (ratMat ξ) := by sorry
