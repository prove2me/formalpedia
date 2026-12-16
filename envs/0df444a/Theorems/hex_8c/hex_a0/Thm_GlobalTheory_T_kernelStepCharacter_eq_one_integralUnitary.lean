-- Prove2me | Theorems.hex_8c.hex_a0.Thm_GlobalTheory_T_kernelStepCharacter_eq_one_integralUnitary
-- name    : GlobalTheory.T.kernelStepCharacter_eq_one_integralUnitary
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T14:22:19.096823+00:00
-- url     : https://prove2.me/theorems/8ca0a76a-15c2-5dc0-94af-2bc87ab35411
-- title:
--   T: kernel Step Character eq one integral Unitary
-- statement:
--   The T construction uses the kernel Step Character eq one integral Unitary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/KernelStepCharacterEqOneIntegralUnitaryStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/KernelStepCharacterEqOneIntegralUnitaryStatement.lean#L6-L7

import Mathlib
import Definitions.hex_90.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelStepCharacterEqOneIntegralUnitary
import Definitions.hex_e8.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnderTie
import Definitions.hex_1c.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelStepCharacterEqOneIntegralUnitaryStatement
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.Ker Formalism.L2.DIV GlobalTheory.TwU GlobalTheory.TwV
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.kernelStepCharacter_eq_one_integralUnitary : UnderTie (fun {D L hT Gi Gl Kc Y cX ex t u μ St} A dtU a => ∀ i < D.R.m, ∀ y : (letI := D.host.cmStar; Formalism.L2.Herm.unitaryOneFiniteAdeles D.sp.cm), Matrix.GeneralLinearGroup.det y.1 ∈ intU D.host.F D.host.E → (∀ v, UnderSB t μ v → Formalism.UG.prV (E := D.host.E) v ((Matrix.GeneralLinearGroup.det y.1 : (AfE D.host.F D.host.E)ˣ) : AfE D.host.F D.host.E) = 1) → (t.O u μ).mt (i + 1) (dtU y) = 1) := by sorry
