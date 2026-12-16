-- Prove2me | Theorems.hex_ad.hex_6d.Thm_Formalism_L2_KerInert_ScalM_mInv_fdOfCharts
-- name    : Formalism.L2.KerInert.ScalM.mInv_fdOfCharts
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T07:15:25.007039+00:00
-- url     : https://prove2.me/theorems/ad6d5052-6d25-5ca3-a4bd-bc56f7f2c739
-- title:
--   Scal M: m Inv fd Of Charts
-- statement:
--   The Scal M construction uses the m Inv fd Of Charts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/MInvFdOfCharts.lean#L53-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/MInvFdOfCharts.lean#L53-L64

import Definitions.hex_2a.hex_94.Def_Formalism_LocalToGlobal_InertKernelTheory_ScalG
import Definitions.hex_ce.hex_28.Def_Formalism_LocalToGlobal_InertKernelTheory_FrameInt
import Definitions.hex_46.hex_a6.Def_Formalism_LocalToGlobal_PairingIndexBounds_OrthogonalChartLevels_FrecAt
import Definitions.hex_fc.hex_09.Def_Formalism_LocalToGlobal_PairingIndexBounds_OrthogonalChartLevels_SameChart
import Definitions.hex_dd.hex_c2.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_MInvFdOfCharts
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
variable {p : ℕ} [Fact p.Prime] {X : Sys p} {D : D7}

theorem Formalism.L2.KerInert.ScalM.mInv_fdOfCharts (cp : ChartPts X D) (a : 𝓞 D.host.E) (bad : Finset (HeightOneSpectrum (𝓞 D.host.F))) :
    Formalism.L2.KerInert.RepFrame.MInv X (fdOfCharts cp a bad).frM := by sorry
