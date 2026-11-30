-- Prove2me | Theorems.hex_b9.hex_64.Thm_PI_Dv_ProjGramW_stdE_li
-- name    : PI.Dv.ProjGramW.stdE_li
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-25T05:30:16.962124+00:00
-- url     : https://prove2.me/theorems/b9648775-cea4-5fca-9a5b-2ac82c5812ff
-- title:
--   Proj Gram W: std E li
-- statement:
--   The Proj Gram W construction uses the std E li property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ProjectionGramMatrices/IdxDet.lean#L75-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ProjectionGramMatrices/IdxDet.lean#L75-L80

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

theorem PI.Dv.ProjGramW.stdE_li (d : ℕ) : LinearIndependent K (stdE (K := K) d) := by sorry
