-- Prove2me | Theorems.hex_59.hex_f1.Thm_GroundTheory_Automorphic_GL2Classical_exists_bound_liftEquiv_cuspForm
-- name    : GroundTheory.Automorphic.GL2Classical.exists_bound_liftEquiv_cuspForm
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T12:29:19.709084+00:00
-- url     : https://prove2.me/theorems/59f10233-d9e0-5661-baab-c2be32acabdf
-- title:
--   GL2 Classical: exists bound lift Equiv cusp Form
-- statement:
--   The GL2 Classical construction uses the exists bound lift Equiv cusp Form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/Growth.lean#L34-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/Growth.lean#L34-L48

import Mathlib
import Definitions.hex_65.hex_a7.Def_GroundTheory_AutomorphicForms_GL2Classical_IsWeightLevelAdelicLift
import Definitions.hex_c5.hex_e1.Def_GroundTheory_AutomorphicForms_GL2Classical_Growth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix CongruenceSubgroup UpperHalfPlane ModularForm Filter Topology
open scoped MatrixGroups ModularForm
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GL2Classical
open AdelicGLn AutomorphicForm
variable {N : ℕ} [NeZero N] {k : ℤ}

theorem GroundTheory.Automorphic.GL2Classical.exists_bound_liftEquiv_cuspForm (f : CuspForm (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) k) :
    ∃ C, ∀ g, ‖(liftEquiv N k f.toSlashInvariantForm : AdelicGL ℚ 2 → ℂ) g‖ ≤ C := by sorry
