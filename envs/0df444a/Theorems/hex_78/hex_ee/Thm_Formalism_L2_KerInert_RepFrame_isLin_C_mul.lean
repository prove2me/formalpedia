-- Prove2me | Theorems.hex_78.hex_ee.Thm_Formalism_L2_KerInert_RepFrame_isLin_C_mul
-- name    : Formalism.L2.KerInert.RepFrame.isLin_C_mul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T07:03:13.50748+00:00
-- url     : https://prove2.me/theorems/78ee8814-fea8-59dd-9549-da7958219769
-- title:
--   Rep Frame: is Lin C mul
-- statement:
--   The Rep Frame construction uses the is Lin C mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/RepFrame.lean#L267-L269
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/RepFrame.lean#L267-L269

import Definitions.hex_c1.hex_11.Def_Formalism_LocalToGlobal_InertKernelTheory_FrameLatMap
import Definitions.hex_fc.hex_19.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_LocalLevelIsKOneAtT
import Definitions.hex_86.hex_9c.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementJets
import Definitions.hex_d4.hex_df.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntBasis
import Definitions.hex_ee.hex_83.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_RepFrame
import Theorems.hex_4e.hex_f0.Thm_Formalism_E_FockPermanent_lin_repr
import Theorems.hex_50.hex_1c.Thm_Formalism_L2_G_Pend_lin_repr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.RepFrame
open Formalism.MainNotions.FormalGroupSystem Formalism.L2.Th1.D Formalism.L2.Th1.Top Formalism.L2.KerInert.K1
open Formalism.InvariantFactorPaths.G7 (UnrOK)
open Formalism.L2.Th1.CM (MaximalUnramifiedExtension)
open Formalism.L2.G.Pend (Frm zOfX lin_repr)
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker
variable {σ : Type} [Fintype σ] {K : Type} [Field K]

theorem Formalism.L2.KerInert.RepFrame.isLin_C_mul (a : K) {L : MvPowerSeries σ K} (h : IsLin L) : IsLin (MvPowerSeries.C a * L) := by sorry
