-- Prove2me | Theorems.hex_4c.hex_40.Thm_P2M_Formalism_L2_KerInert_IntegralUnitSubstitution_expMv_zero__2f19dba9ecf6
-- name    : P2M_Formalism_L2_KerInert_IntegralUnitSubstitution_expMv_zero__2f19dba9ecf6
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-08T03:07:44.682889+00:00
-- url     : https://prove2.me/theorems/4c40c40b-426f-56df-b832-35008d06a040
-- title:
--   P2 M Formalism L2 Ker Inert Integral Unit Substitution exp Mv zero  2f19dba9ecf6: P2 M Formalism L2 Ker Inert Integral Unit Substitution exp Mv zero  2f19dba9ecf6
-- statement:
--   The P2 M Formalism L2 Ker Inert Integral Unit Substitution exp Mv zero  2f19dba9ecf6 construction uses the P2 M Formalism L2 Ker Inert Integral Unit Substitution exp Mv zero  2f19dba9ecf6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/IntUnit.lean#L30-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/IntUnit.lean#L30-L32

import Definitions.hex_4c.hex_6c.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsMMInv
import Definitions.hex_2e.hex_5b.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsBasis
import Definitions.hex_86.hex_a4.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementCc
import Definitions.hex_c6.hex_e8.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_CurveIdealPrimeReduction
import Definitions.hex_d6.hex_2d.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementModel
import Definitions.hex_d4.hex_df.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntBasis
import Definitions.hex_6d.hex_8b.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_FormalExponentialAgree
import Definitions.hex_f0.hex_68.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_FirstGeometricConditionOfProperties
import Definitions.hex_b3.hex_26.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FormalGroupCommon_ExpLog
import Definitions.hex_a3.hex_c3.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntUnit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.IntegralUnitSubstitution
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.GL3Theta Formalism.MainNotions.Ext Formalism.MainNotions.Ext.CutA
variable {p : ℕ} [Fact p.Prime]

theorem P2M_Formalism_L2_KerInert_IntegralUnitSubstitution_expMv_zero__2f19dba9ecf6 {σ : Type} : Formalism.MainNotions.TaylorLogMetric.expMv (0 : MvPowerSeries σ ℂ_[p]) = 1 := by sorry

alias «Formalism».«L2».«KerInert».«IntegralUnitSubstitution».«expMv_zero'» := P2M_Formalism_L2_KerInert_IntegralUnitSubstitution_expMv_zero__2f19dba9ecf6
