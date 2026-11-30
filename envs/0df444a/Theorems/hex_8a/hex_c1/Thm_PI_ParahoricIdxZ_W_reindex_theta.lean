-- Prove2me | Theorems.hex_8a.hex_c1.Thm_PI_ParahoricIdxZ_W_reindex_theta
-- name    : PI.ParahoricIdxZ.W.reindex_theta
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T08:35:54.890632+00:00
-- url     : https://prove2.me/theorems/8ac12ae6-992a-4a72-a399-8e5ce3cbba94
-- title:
--   W: reindex theta
-- statement:
--   The W construction uses the reindex theta property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ParahoricIndexCount/ThetaInjective.lean#L25-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ParahoricIndexCount/ThetaInjective.lean#L25-L30

import Mathlib
import Definitions.hex_46.hex_3d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ParahoricIndexCount_Development
import Definitions.hex_54.hex_2f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ParahoricIndexCount_ThetaInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open PI PI.ParahoricIdxZ PI.ParahoricIdxZ.W
variable {F : Type} [Field F] (O : Subring F) (ϖ : F)

theorem PI.ParahoricIdxZ.W.reindex_theta {a t : ℕ} {R : Type} (A : Matrix (Fin a) (Fin a) R)
    (B : Matrix (Fin a) (Fin t) R) (C : Matrix (Fin t) (Fin a) R) (D : Matrix (Fin t) (Fin t) R) :
    Matrix.reindex finSumFinEquiv.symm finSumFinEquiv.symm (theta A B C D) =
      Matrix.fromBlocks A B C D := by sorry
