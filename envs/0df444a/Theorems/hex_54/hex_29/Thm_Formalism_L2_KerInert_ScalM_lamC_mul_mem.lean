-- Prove2me | Theorems.hex_54.hex_29.Thm_Formalism_L2_KerInert_ScalM_lamC_mul_mem
-- name    : Formalism.L2.KerInert.ScalM.lamC_mul_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T07:09:17.975993+00:00
-- url     : https://prove2.me/theorems/54298e6c-378b-57c5-98ca-a6797ad9c595
-- title:
--   Scal M: lam C mul mem
-- statement:
--   The Scal M construction uses the lam C mul mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/MInvFdOfCharts.lean#L34-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/MInvFdOfCharts.lean#L34-L37

import Definitions.hex_2a.hex_94.Def_Formalism_LocalToGlobal_InertKernelTheory_ScalG
import Definitions.hex_ce.hex_28.Def_Formalism_LocalToGlobal_InertKernelTheory_FrameInt
import Definitions.hex_46.hex_a6.Def_Formalism_LocalToGlobal_PairingIndexBounds_OrthogonalChartLevels_FrecAt
import Definitions.hex_fc.hex_09.Def_Formalism_LocalToGlobal_PairingIndexBounds_OrthogonalChartLevels_SameChart
import Definitions.hex_dd.hex_c2.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_MInvFdOfCharts
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Formalism.MainNotions Formalism.L2.Ker
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.ScalM
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.PairingIndexBounds.F
variable {p : ℕ} [Fact p.Prime] (lam : TaylorLogMetric.Qbar →+* ℂ_[p])

theorem Formalism.L2.KerInert.ScalM.lamC_mul_mem {s t : ℂ} (hs : s ∈ TaylorLogMetric.Qbar) (ht : t ∈ TaylorLogMetric.Qbar) :
    TaylorLogMetric.lamC lam (s * t) = TaylorLogMetric.lamC lam s * TaylorLogMetric.lamC lam t := by sorry
