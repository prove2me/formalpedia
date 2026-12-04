-- Prove2me | Theorems.hex_d6.hex_46.Thm_Formalism_L2_KerInert_RepFrame_sum3
-- name    : Formalism.L2.KerInert.RepFrame.sum3
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T07:02:25.876422+00:00
-- url     : https://prove2.me/theorems/d6467ca8-d8db-58d8-8e73-450aca54e29c
-- title:
--   Rep Frame: sum3
-- statement:
--   The Rep Frame construction uses the sum3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/RepFrame.lean#L625-L634
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/RepFrame.lean#L625-L634

import Definitions.hex_c1.hex_11.Def_Formalism_LocalToGlobal_InertKernelTheory_FrameLatMap
import Definitions.hex_fc.hex_19.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_LocalLevelIsKOneAtT
import Definitions.hex_86.hex_9c.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementJets
import Definitions.hex_d4.hex_df.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntBasis
import Definitions.hex_ee.hex_83.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_RepFrame
import Theorems.hex_16.hex_6f.Thm_Formalism_L2_G_Pend_dualT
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
open Formalism.L2.G.Pend (k0ToC wittFractionAlgebraCp Frm invF zOfX tw mAt rank_eq mAt_mul Pi Qi dualT)
open Formalism.L2.Th1.CM (MaximalUnramifiedExtension)
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker
variable {R : Type} [CommRing R] {ι κ κ' : Type} [Fintype ι] [Fintype κ] [Fintype κ']

theorem Formalism.L2.KerInert.RepFrame.sum3 (F : ι → κ → R) (G : ι → κ' → R) (Z : κ → R) (W : κ' → R) :
    ∑ i, (∑ k, F i k * Z k) * (∑ k', G i k' * W k') = ∑ k, ∑ k', (∑ i, F i k * G i k') * Z k * W k' := by sorry
