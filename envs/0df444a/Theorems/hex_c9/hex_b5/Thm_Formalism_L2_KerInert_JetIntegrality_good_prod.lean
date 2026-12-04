-- Prove2me | Theorems.hex_c9.hex_b5.Thm_Formalism_L2_KerInert_JetIntegrality_good_prod
-- name    : Formalism.L2.KerInert.JetIntegrality.good_prod
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T04:18:32.537543+00:00
-- url     : https://prove2.me/theorems/c9b5259c-cc35-54e6-9037-8a6f88179c7b
-- title:
--   Jet Integrality: good prod
-- statement:
--   The Jet Integrality construction uses the good prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/TestVectorMemSchwartzBruhat.lean#L85-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/TestVectorMemSchwartzBruhat.lean#L85-L87

import Definitions.hex_86.hex_9c.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementJets
import Definitions.hex_97.hex_22.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_NormNatCoprime
import Definitions.hex_5b.hex_6b.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_ThirdClauseIntegralCombination
import Definitions.hex_5a.hex_b3.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PLinkThU
import Definitions.hex_9b.hex_89.Def_Formalism_FormalGroupLog_FormalGroupLogProofs_ChainRule
import Definitions.hex_b7.hex_b7.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_TestVectorMemSchwartzBruhat
import Theorems.hex_27.hex_96.Thm_Formalism_FG_InjVAux_good_prod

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
variable {p : ℕ} [Fact p.Prime] {σ ι : Type*}
variable (δ : ι → MvPowerSeries σ ℂ_[p] →+ MvPowerSeries σ ℂ_[p])
variable {δ}

theorem Formalism.L2.KerInert.JetIntegrality.good_prod {α : Type*} (hmul : ∀ j F G, δ j (F * G) = δ j F * G + F * δ j G) (h1 : ∀ j, δ j 1 = 0)
    (s : Finset α) (f : α → MvPowerSeries σ ℂ_[p]) (h : ∀ a ∈ s, Good δ (f a)) : Good δ (∏ a ∈ s, f a) := by sorry
