-- Prove2me | Theorems.hex_63.hex_4b.Thm_Formalism_L2_KerInert_JetIntegrality_hsX
-- name    : Formalism.L2.KerInert.JetIntegrality.hsX
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T04:19:19.976521+00:00
-- url     : https://prove2.me/theorems/634b5e7f-0e80-5e87-bbe1-fa2ca714ac60
-- title:
--   Jet Integrality: hs X
-- statement:
--   The Jet Integrality construction uses the hs X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/TestVectorMemSchwartzBruhat.lean#L240-L241
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/TestVectorMemSchwartzBruhat.lean#L240-L241

import Definitions.hex_86.hex_9c.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementJets
import Definitions.hex_97.hex_22.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_NormNatCoprime
import Definitions.hex_5b.hex_6b.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_ThirdClauseIntegralCombination
import Definitions.hex_5a.hex_b3.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PLinkThU
import Definitions.hex_9b.hex_89.Def_Formalism_FormalGroupLog_FormalGroupLogProofs_ChainRule
import Definitions.hex_b7.hex_b7.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_TestVectorMemSchwartzBruhat
import Theorems.hex_9e.hex_37.Thm_Formalism_ELL_FormalGroupCubeJets_hsX
import Theorems.hex_b4.hex_23.Thm_Formalism_FG_FormalGroupCoefficients_hsX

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
variable {p : ℕ} [Fact p.Prime] {r : ℕ}

theorem Formalism.L2.KerInert.JetIntegrality.hsX (i : Fin r) : PowerSeries.HasSubst (MvPowerSeries.X i : MvPowerSeries (Fin r) ℂ_[p]) := by sorry
