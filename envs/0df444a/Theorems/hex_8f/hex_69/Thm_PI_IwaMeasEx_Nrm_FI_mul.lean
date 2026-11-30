-- Prove2me | Theorems.hex_8f.hex_69.Thm_PI_IwaMeasEx_Nrm_FI_mul
-- name    : PI.IwaMeasEx.Nrm.FI_mul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:45:11.136269+00:00
-- url     : https://prove2.me/theorems/8f6992ce-f4b3-58ef-80b2-58a7d7bd2640
-- title:
--   Nrm: FI mul
-- statement:
--   The Nrm construction uses the FI mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/IwasawaMeasureExistence/AlgebraMapIntMemIntAd.lean#L347-L402
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/IwasawaMeasureExistence/AlgebraMapIntMemIntAd.lean#L347-L402

import Definitions.hex_96.hex_7e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_T2SpaceFiniteAdelesExt
import Definitions.hex_d6.hex_4f.Def_Formalism_LocalToGlobal_GlobalTheory_GL1_CompactFixesLattice_AdeleIntA
import Definitions.hex_6a.hex_57.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_AlgebraMapIntMemIntAd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.IwaMeasEx PI.IwaMeasEx.Nrm
open NumberField IsDedekindDomain
open scoped TensorProduct nonZeroDivisors
open Formalism.MainNotions.S
open Formalism.L2.S.S7.GLOne
variable (I : AutInst)

theorem PI.IwaMeasEx.Nrm.FI_mul (u v : (AEf I)ˣ) : FI I (u * v) = FI I u * FI I v := by sorry
