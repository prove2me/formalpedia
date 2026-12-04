-- Prove2me | Theorems.hex_c0.hex_51.Thm_Formalism_L2_KerInert_JetIntegrality_integral_pderiv
-- name    : Formalism.L2.KerInert.JetIntegrality.integral_pderiv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T04:18:57.095511+00:00
-- url     : https://prove2.me/theorems/c051e179-b24d-54b5-9cfd-d177bb4b3544
-- title:
--   Jet Integrality: integral pderiv
-- statement:
--   The Jet Integrality construction uses the integral pderiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/TestVectorMemSchwartzBruhat.lean#L175-L180
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/TestVectorMemSchwartzBruhat.lean#L175-L180

import Definitions.hex_86.hex_9c.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementJets
import Definitions.hex_97.hex_22.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_NormNatCoprime
import Definitions.hex_5b.hex_6b.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_ThirdClauseIntegralCombination
import Definitions.hex_5a.hex_b3.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PLinkThU
import Definitions.hex_9b.hex_89.Def_Formalism_FormalGroupLog_FormalGroupLogProofs_ChainRule
import Definitions.hex_b7.hex_b7.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_TestVectorMemSchwartzBruhat
import Theorems.hex_b2.hex_c6.Thm_Formalism_ELL_FormalGroupCubeJets_integral_pderiv
import Theorems.hex_82.hex_f9.Thm_Formalism_ELL_SubstitutionCoefficientCongruence_integral_pderiv
import Theorems.hex_a4.hex_2d.Thm_Formalism_InvariantFactorPaths_G7_GramFrameCompositionLinFacts_integral_pderiv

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
variable {p : ℕ} [Fact p.Prime]

theorem Formalism.L2.KerInert.JetIntegrality.integral_pderiv {σ : Type*} (j : σ) {G : MvPowerSeries σ ℂ_[p]} (hG : IntegralMv G) :
    IntegralMv (MvPowerSeries.pderiv ℂ_[p] j G) := by sorry
