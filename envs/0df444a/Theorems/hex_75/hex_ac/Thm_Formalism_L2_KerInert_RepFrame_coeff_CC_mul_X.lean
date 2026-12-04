-- Prove2me | Theorems.hex_75.hex_ac.Thm_Formalism_L2_KerInert_RepFrame_coeff_CC_mul_X
-- name    : Formalism.L2.KerInert.RepFrame.coeff_CC_mul_X
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T07:02:32.557993+00:00
-- url     : https://prove2.me/theorems/75ac93f6-d0af-5146-a488-616e07f7860c
-- title:
--   Rep Frame: coeff CC mul X
-- statement:
--   The Rep Frame construction uses the coeff CC mul X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/RepFrame.lean#L477-L484
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/RepFrame.lean#L477-L484

import Definitions.hex_c1.hex_11.Def_Formalism_LocalToGlobal_InertKernelTheory_FrameLatMap
import Definitions.hex_fc.hex_19.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_LocalLevelIsKOneAtT
import Definitions.hex_86.hex_9c.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementJets
import Definitions.hex_d4.hex_df.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntBasis
import Definitions.hex_ee.hex_83.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_RepFrame
import Theorems.hex_69.hex_c9.Thm_Formalism_L2_G_Pend_mAt_mul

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
open Formalism.L2.G.Pend (k0ToC wittFractionAlgebraCp Frm invF zOfX tw mAt rank_eq mAt_mul Pi Qi)
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker
variable {σ : Type} {K : Type} [Field K]

theorem Formalism.L2.KerInert.RepFrame.coeff_CC_mul_X [DecidableEq σ] (a c : K) (z y : σ) :
    MvPowerSeries.coeff (Finsupp.single y 1)
      (MvPowerSeries.C a * MvPowerSeries.C c * MvPowerSeries.X z : MvPowerSeries σ K) = if z = y then a * c else 0 := by sorry
