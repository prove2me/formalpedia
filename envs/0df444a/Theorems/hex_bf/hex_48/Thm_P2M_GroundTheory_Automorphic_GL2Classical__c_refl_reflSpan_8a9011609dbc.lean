-- Prove2me | Theorems.hex_bf.hex_48.Thm_P2M_GroundTheory_Automorphic_GL2Classical__c_refl_reflSpan_8a9011609dbc
-- name    : P2M_GroundTheory_Automorphic_GL2Classical__c_refl_reflSpan_8a9011609dbc
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T09:13:20.95749+00:00
-- url     : https://prove2.me/theorems/bf48b0eb-ab90-5059-8154-72c0a9de8c7a
-- title:
--   P2 M Ground Theory Automorphic GL2 Classical  c refl refl Span 8a9011609dbc: P2 M Ground Theory Automorphic GL2 Classical  c refl refl Span 8a9011609dbc
-- statement:
--   The P2 M Ground Theory Automorphic GL2 Classical  c refl refl Span 8a9011609dbc construction uses the P2 M Ground Theory Automorphic GL2 Classical  c refl refl Span 8a9011609dbc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/IrreducibleSpan.lean#L418-L426
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/IrreducibleSpan.lean#L418-L426

import Mathlib
import Definitions.hex_93.hex_af.Def_GroundTheory_AutomorphicForms_GL2Classical_CuspWeights
import Definitions.hex_b4.hex_34.Def_GroundTheory_AutomorphicForms_GL2Classical_EigenformTranslatesIrreducible
import Definitions.hex_8b.hex_3d.Def_GroundTheory_AutomorphicForms_GL2Classical_IrreducibleSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix CongruenceSubgroup ModularForm Complex
open UpperHalfPlane hiding I I_re I_im
open scoped MatrixGroups ModularForm
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GL2Classical
open AdelicGLn AutomorphicForm
set_option linter.unusedSectionVars false
variable {N : ℕ} [NeZero N] {k : ℤ} (f : CuspForm (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) k)

theorem P2M_GroundTheory_Automorphic_GL2Classical__c_refl_reflSpan_8a9011609dbc {y : archCompact ℚ 2} (hy : IsRefl y) {s : cuspForms ℚ 2} (hs : s ∈ reflSpan f) :
    σc y s ∈ translateSpanCusp f := by sorry

alias «GroundTheory».«Automorphic».«GL2Classical».«σc_refl_reflSpan» := P2M_GroundTheory_Automorphic_GL2Classical__c_refl_reflSpan_8a9011609dbc
