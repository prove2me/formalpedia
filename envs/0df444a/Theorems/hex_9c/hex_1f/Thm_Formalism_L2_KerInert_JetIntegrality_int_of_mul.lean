-- Prove2me | Theorems.hex_9c.hex_1f.Thm_Formalism_L2_KerInert_JetIntegrality_int_of_mul
-- name    : Formalism.L2.KerInert.JetIntegrality.int_of_mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T04:15:23.348483+00:00
-- url     : https://prove2.me/theorems/9c1f9414-6889-5f8d-8237-b4530970d7c4
-- title:
--   Jet Integrality: int of mul
-- statement:
--   The Jet Integrality construction uses the int of mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/TestVectorMemSchwartzBruhat.lean#L637-L639
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/TestVectorMemSchwartzBruhat.lean#L637-L639

import Definitions.hex_86.hex_9c.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementJets
import Definitions.hex_97.hex_22.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_NormNatCoprime
import Definitions.hex_5b.hex_6b.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_ThirdClauseIntegralCombination
import Definitions.hex_5a.hex_b3.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PLinkThU
import Definitions.hex_9b.hex_89.Def_Formalism_FormalGroupLog_FormalGroupLogProofs_ChainRule
import Definitions.hex_b7.hex_b7.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_TestVectorMemSchwartzBruhat
import Theorems.hex_56.hex_ea.Thm_Formalism_L2_Th1_C_USideB_int_of_mul
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert
open Formalism.L2.KerInert.JetIntegrality
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker
open Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
variable {p : ℕ} [Fact p.Prime]

theorem Formalism.L2.KerInert.JetIntegrality.int_of_mul {f g : PowerSeries ℂ_[p]} (hf : ∀ n, IsIntP (PowerSeries.coeff n f))
    (hg : ∀ n, IsIntP (PowerSeries.coeff n g)) : ∀ n, IsIntP (PowerSeries.coeff n (f * g)) := by sorry
