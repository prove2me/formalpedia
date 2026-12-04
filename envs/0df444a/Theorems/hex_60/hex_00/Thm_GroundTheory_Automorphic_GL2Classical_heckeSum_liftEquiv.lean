-- Prove2me | Theorems.hex_60.hex_00.Thm_GroundTheory_Automorphic_GL2Classical_heckeSum_liftEquiv
-- name    : GroundTheory.Automorphic.GL2Classical.heckeSum_liftEquiv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T19:59:32.916146+00:00
-- url     : https://prove2.me/theorems/600006cf-93f1-51a1-85ef-51caf09548a0
-- title:
--   GL2 Classical: hecke Sum lift Equiv
-- statement:
--   The GL2 Classical construction uses the hecke Sum lift Equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/HeckeOperator.lean#L383-L392
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/HeckeOperator.lean#L383-L392

import Mathlib
import Definitions.hex_44.hex_9d.Def_GroundTheory_AutomorphicForms_GL2Classical_HeckeCosets
import Definitions.hex_71.hex_3f.Def_GroundTheory_AutomorphicForms_GL2Classical_Automorphic
import Definitions.hex_1b.hex_8d.Def_GroundTheory_AutomorphicForms_HeckeAlgebraLevel
import Definitions.hex_41.hex_a4.Def_GroundTheory_AutomorphicForms_GL2Classical_HeckeOperator
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix MeasureTheory CongruenceSubgroup
open UpperHalfPlane hiding I I_re I_im
open scoped Pointwise MatrixGroups ModularForm
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GL2Classical
open AdelicGLn AutomorphicForm
set_option linter.unusedSectionVars false
variable {k : ℤ}
variable (N : ℕ) [NeZero N] (p : ℕ) [NeZero p]
variable [Fact p.Prime]

theorem GroundTheory.Automorphic.GL2Classical.heckeSum_liftEquiv (f : SlashInvariantForm (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) k) :
    heckeSum N p (liftEquiv N k f : AdelicGL ℚ 2 → ℂ) =
      heckeConst p k • (liftEquiv N k (heckeSlash N p k f) : AdelicGL ℚ 2 → ℂ) := by sorry
