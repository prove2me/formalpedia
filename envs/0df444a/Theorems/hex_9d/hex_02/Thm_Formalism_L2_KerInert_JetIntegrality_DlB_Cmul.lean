-- Prove2me | Theorems.hex_9d.hex_02.Thm_Formalism_L2_KerInert_JetIntegrality_DlB_Cmul
-- name    : Formalism.L2.KerInert.JetIntegrality.DlB_Cmul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T04:17:22.079274+00:00
-- url     : https://prove2.me/theorems/9d0267ac-decf-5f89-abd6-5cac84cdb555
-- title:
--   Jet Integrality: Dl B Cmul
-- statement:
--   The Jet Integrality construction uses the Dl B Cmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/TestVectorMemSchwartzBruhat.lean#L447-L453
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/TestVectorMemSchwartzBruhat.lean#L447-L453

import Definitions.hex_86.hex_9c.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementJets
import Definitions.hex_97.hex_22.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_NormNatCoprime
import Definitions.hex_5b.hex_6b.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_ThirdClauseIntegralCombination
import Definitions.hex_5a.hex_b3.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PLinkThU
import Definitions.hex_9b.hex_89.Def_Formalism_FormalGroupLog_FormalGroupLogProofs_ChainRule
import Definitions.hex_b7.hex_b7.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_TestVectorMemSchwartzBruhat
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
variable {D : D7} {N N' r : ℕ} {p : ℕ} [Fact p.Prime] (lam : Qbar →+* ℂ_[p])
variable (b : Fin r → Matrix (Fin N') (Fin N) D.host.E)

theorem Formalism.L2.KerInert.JetIntegrality.DlB_Cmul (l : List (Fin r)) (a : ℂ_[p]) (G : MvPowerSeries (D.what₂.Tau × Fin N' × Fin N) ℂ_[p]) :
    DlB lam b l (algebraMap ℂ_[p] _ a * G) = algebraMap ℂ_[p] _ a * DlB lam b l G := by sorry
