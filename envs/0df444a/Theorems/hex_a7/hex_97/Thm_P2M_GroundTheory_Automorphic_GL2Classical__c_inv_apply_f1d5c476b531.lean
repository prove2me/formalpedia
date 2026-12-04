-- Prove2me | Theorems.hex_a7.hex_97.Thm_P2M_GroundTheory_Automorphic_GL2Classical__c_inv_apply_f1d5c476b531
-- name    : P2M_GroundTheory_Automorphic_GL2Classical__c_inv_apply_f1d5c476b531
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T09:15:47.866958+00:00
-- url     : https://prove2.me/theorems/a797ece5-aff7-577a-b235-3ceb5f3eeb86
-- title:
--   P2 M Ground Theory Automorphic GL2 Classical  c inv apply f1d5c476b531: P2 M Ground Theory Automorphic GL2 Classical  c inv apply f1d5c476b531
-- statement:
--   The P2 M Ground Theory Automorphic GL2 Classical  c inv apply f1d5c476b531 construction uses the P2 M Ground Theory Automorphic GL2 Classical  c inv apply f1d5c476b531 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/IrreducibleSpan.lean#L415-L416
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/IrreducibleSpan.lean#L415-L416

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

theorem P2M_GroundTheory_Automorphic_GL2Classical__c_inv_apply_f1d5c476b531 (y : archCompact ℚ 2) (ψ : cuspForms ℚ 2) : σc y⁻¹ (σc y ψ) = ψ := by sorry

alias «GroundTheory».«Automorphic».«GL2Classical».«σc_inv_apply» := P2M_GroundTheory_Automorphic_GL2Classical__c_inv_apply_f1d5c476b531
