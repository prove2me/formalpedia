-- Prove2me | Theorems.hex_89.hex_ef.Thm_PI_IwaMeasEx_Nrm_intOE_of_int
-- name    : PI.IwaMeasEx.Nrm.intOE_of_int
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:45:18.677559+00:00
-- url     : https://prove2.me/theorems/89efdbf2-bde7-5dcd-b6f1-9ce06b7f4275
-- title:
--   Nrm: int OE of int
-- statement:
--   The Nrm construction uses the int OE of int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/IwasawaMeasureExistence/AlgebraMapIntMemIntAd.lean#L40-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/IwasawaMeasureExistence/AlgebraMapIntMemIntAd.lean#L40-L44

import Definitions.hex_96.hex_7e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_T2SpaceFiniteAdelesExt
import Definitions.hex_d6.hex_4f.Def_Formalism_LocalToGlobal_GlobalTheory_GL1_CompactFixesLattice_AdeleIntA
import Definitions.hex_6a.hex_57.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_AlgebraMapIntMemIntAd
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem PI.IwaMeasEx.Nrm.intOE_of_int (a : 𝓞 F) : algebraMap F E (algebraMap (𝓞 F) F a) ∈ Formalism.UG.intOE E := by sorry
