-- Prove2me | Theorems.hex_4e.hex_58.Thm_GroundTheory_Automorphic_GL2Classical_gkfSpan_liftCusp_irreducible
-- name    : GroundTheory.Automorphic.GL2Classical.gkfSpan_liftCusp_irreducible
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T09:21:56.314461+00:00
-- url     : https://prove2.me/theorems/4e580aa7-3eb3-5b6c-9648-98b8d8135199
-- title:
--   GL2 Classical: gkf Span lift Cusp irreducible
-- statement:
--   The GL2 Classical construction uses the gkf Span lift Cusp irreducible property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/Irreducible.lean#L56-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/Irreducible.lean#L56-L82

import Mathlib
import Definitions.hex_8b.hex_3d.Def_GroundTheory_AutomorphicForms_GL2Classical_IrreducibleSpan
import Definitions.hex_71.hex_c2.Def_GroundTheory_AutomorphicForms_GL2Classical_Irreducible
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
local notation "𝕢₁" => Function.Periodic.qParam 1
variable {N : ℕ} [NeZero N] {k : ℤ}

theorem GroundTheory.Automorphic.GL2Classical.gkfSpan_liftCusp_irreducible (f : CuspForm (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) k)
    (hf : ∀ (p : ℕ) [Fact p.Prime], ∃ c : ℂ, heckeCusp N p k f = c • f)
    (hf1 : (qExpansion 1 f).coeff 1 = 1) :
    gkfSpan (liftCusp f) ≠ ⊥ ∧ ∀ W : Submodule ℂ (cuspForms ℚ 2), IsGKFStable W →
      W ≤ gkfSpan (liftCusp f) → W = ⊥ ∨ W = gkfSpan (liftCusp f) := by sorry
