-- Prove2me | Theorems.hex_52.hex_b6.Thm_GroundTheory_Automorphic_GJGlobal_norm_apply_fst_le_height
-- name    : GroundTheory.Automorphic.GJGlobal.norm_apply_fst_le_height
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T09:18:58.712295+00:00
-- url     : https://prove2.me/theorems/52b67d1a-9de8-59ac-a2a6-e7853c12b66d
-- title:
--   GJGlobal: norm apply fst le height
-- statement:
--   The GJGlobal construction uses the norm apply fst le height property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobalLatticeBounds.lean#L34-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobalLatticeBounds.lean#L34-L38

import Mathlib
import Definitions.hex_b8.hex_e6.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalLattice
import Definitions.hex_5a.hex_3a.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalLatticeBounds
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
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

theorem GroundTheory.Automorphic.GJGlobal.norm_apply_fst_le_height (g : AdelicGLn.AdelicGL K n) (i j : Fin n)
    (w : InfinitePlace K) :
    ‖((g : Matrix (Fin n) (Fin n) 𝔸[K]) i j).1 w‖ ≤ AutomorphicForm.height g := by sorry
