-- Prove2me | Theorems.hex_73.hex_07.Thm_PI_InvTopW_basisE_mem
-- name    : PI.InvTopW.basisE_mem
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-25T08:16:50.296202+00:00
-- url     : https://prove2.me/theorems/7307ff93-d865-521d-a96c-b0f7af57d46d
-- title:
--   Inv Top W: basis E mem
-- statement:
--   The Inv Top W construction uses the basis E mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/InvariantTopologyComparison/LinearIndependentOneBeta.lean#L88-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/InvariantTopologyComparison/LinearIndependentOneBeta.lean#L88-L92

import Mathlib
import Definitions.hex_6c.hex_e6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_InvariantTopologyComparison_EntriesLat
import Definitions.hex_10.hex_92.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_InvariantTopologyComparison_LinearIndependentOneBeta
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.InvTopW
open NumberField IsDedekindDomain Matrix Topology Filter
open scoped TensorProduct Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Formalism.MainNotions.S (AutInst uMat)
open Formalism.L2.SG.AdBridge
variable (I : AutInst)

theorem PI.InvTopW.basisE_mem (k : Fin 2) : basisE I k ∈ Formalism.UG.intOE I.E := by sorry
