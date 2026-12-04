-- Prove2me | Theorems.hex_66.hex_88.Thm_GlobalTheory_PhiRootVal_RootOrZero_inv
-- name    : GlobalTheory.PhiRootVal.RootOrZero.inv
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T21:40:17.434029+00:00
-- url     : https://prove2.me/theorems/66886b8b-9847-579c-805c-2d4ecd63e941
-- title:
--   Root Or Zero: inv
-- statement:
--   The Root Or Zero construction uses the inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ChainLocalDataIntegralOffLevels.lean#L24-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ChainLocalDataIntegralOffLevels.lean#L24-L27

import Mathlib
import Definitions.hex_f5.hex_3b.Def_Formalism_LocalToGlobal_KernelLattices_FirstKernelLawReading
import Definitions.hex_d5.hex_7f.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_PeriodLatticeFinitelyGenerated
import Definitions.hex_79.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ChainLocalDataIntegralOffLevels
import Theorems.hex_aa.hex_b7.Thm_Formalism_MainNotions_GL3Columns_IsRatU_inv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker Formalism.L2.Col Formalism.HermitianLatticesTheory Formalism.L2.DIV Classical
open GlobalTheory GlobalTheory.PhiRootVal
variable {K : Type} [Field K]

theorem GlobalTheory.PhiRootVal.RootOrZero.inv {z : K} (hz : RootOrZero z) : RootOrZero z⁻¹ := by sorry
