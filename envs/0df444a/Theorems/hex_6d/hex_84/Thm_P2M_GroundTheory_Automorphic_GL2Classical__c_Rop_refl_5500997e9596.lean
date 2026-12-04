-- Prove2me | Theorems.hex_6d.hex_84.Thm_P2M_GroundTheory_Automorphic_GL2Classical__c_Rop_refl_5500997e9596
-- name    : P2M_GroundTheory_Automorphic_GL2Classical__c_Rop_refl_5500997e9596
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T09:15:49.415636+00:00
-- url     : https://prove2.me/theorems/6d840a4e-917f-5eda-8062-dec37ddd58ce
-- title:
--   P2 M Ground Theory Automorphic GL2 Classical  c Rop refl 5500997e9596: P2 M Ground Theory Automorphic GL2 Classical  c Rop refl 5500997e9596
-- statement:
--   The P2 M Ground Theory Automorphic GL2 Classical  c Rop refl 5500997e9596 construction uses the P2 M Ground Theory Automorphic GL2 Classical  c Rop refl 5500997e9596 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/IrreducibleSpan.lean#L137-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/IrreducibleSpan.lean#L137-L140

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

theorem P2M_GroundTheory_Automorphic_GL2Classical__c_Rop_refl_5500997e9596 {x : archCompact ℚ 2} {w : ℂ} {hw : w ≠ 0} (hK : kMat x = toReal epsilon * kGL w hw)
    (ψ : cuspForms ℚ 2) : σc x (Rop ψ) = (-(starRingEnd ℂ w / w)) • Lop (σc x ψ) := by sorry

alias «GroundTheory».«Automorphic».«GL2Classical».«σc_Rop_refl» := P2M_GroundTheory_Automorphic_GL2Classical__c_Rop_refl_5500997e9596
