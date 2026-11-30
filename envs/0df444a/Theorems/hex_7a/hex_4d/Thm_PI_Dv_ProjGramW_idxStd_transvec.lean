-- Prove2me | Theorems.hex_7a.hex_4d.Thm_PI_Dv_ProjGramW_idxStd_transvec
-- name    : PI.Dv.ProjGramW.idxStd_transvec
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-25T05:29:23.092666+00:00
-- url     : https://prove2.me/theorems/7a4dc0d9-a156-4238-8a80-acc3041965a8
-- title:
--   Proj Gram W: idx Std transvec
-- statement:
--   The Proj Gram W construction uses the idx Std transvec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ProjectionGramMatrices/IdxDet.lean#L452-L459
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ProjectionGramMatrices/IdxDet.lean#L452-L459

import Mathlib
import Definitions.hex_29.hex_7a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ProjectionGramMatrices_AlgebraMapNeZeroOfNotMem
import Definitions.hex_4f.hex_5f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ProjectionGramMatrices_IdxDet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.Dv PI.Dv.ProjGramW
open NumberField IsDedekindDomain Formalism.BasicNotions
variable {K : Type} [Field K] [NumberField K]
variable {V : Type} [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]

theorem PI.Dv.ProjGramW.idxStd_transvec (hI : IdxCalc) (w : HeightOneSpectrum (𝓞 K)) {d : ℕ}
    (t : Matrix.TransvectionStruct (Fin d) K) : idxStd w t.toMatrix = 0 := by sorry
