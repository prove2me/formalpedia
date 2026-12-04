-- Prove2me | Theorems.hex_80.hex_3d.Thm_P2M_GroundTheory_Automorphic_GL2Classical__c_finRepCusp_e1420dff21c9
-- name    : P2M_GroundTheory_Automorphic_GL2Classical__c_finRepCusp_e1420dff21c9
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T09:15:32.996885+00:00
-- url     : https://prove2.me/theorems/803db6b5-e94d-56f4-92c9-9aed58516b5a
-- title:
--   P2 M Ground Theory Automorphic GL2 Classical  c fin Rep Cusp e1420dff21c9: P2 M Ground Theory Automorphic GL2 Classical  c fin Rep Cusp e1420dff21c9
-- statement:
--   The P2 M Ground Theory Automorphic GL2 Classical  c fin Rep Cusp e1420dff21c9 construction uses the P2 M Ground Theory Automorphic GL2 Classical  c fin Rep Cusp e1420dff21c9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/IrreducibleSpan.lean#L181-L183
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/IrreducibleSpan.lean#L181-L183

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

theorem P2M_GroundTheory_Automorphic_GL2Classical__c_finRepCusp_e1420dff21c9 (x : archCompact ℚ 2) (g : FiniteAdelicGL ℚ 2) (ψ : cuspForms ℚ 2) :
    σc x (finRepCusp ℚ 2 g ψ) = finRepCusp ℚ 2 g (σc x ψ) := by sorry

alias «GroundTheory».«Automorphic».«GL2Classical».«σc_finRepCusp» := P2M_GroundTheory_Automorphic_GL2Classical__c_finRepCusp_e1420dff21c9
