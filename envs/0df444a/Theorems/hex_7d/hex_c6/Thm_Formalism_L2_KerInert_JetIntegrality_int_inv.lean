-- Prove2me | Theorems.hex_7d.hex_c6.Thm_Formalism_L2_KerInert_JetIntegrality_int_inv
-- name    : Formalism.L2.KerInert.JetIntegrality.int_inv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T04:18:39.361524+00:00
-- url     : https://prove2.me/theorems/7dc66bb1-b6d8-5d0e-a27a-5896ea9f53ac
-- title:
--   Jet Integrality: int inv
-- statement:
--   The Jet Integrality construction uses the int inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/TestVectorMemSchwartzBruhat.lean#L147-L159
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/TestVectorMemSchwartzBruhat.lean#L147-L159

import Definitions.hex_86.hex_9c.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementJets
import Definitions.hex_97.hex_22.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_NormNatCoprime
import Definitions.hex_5b.hex_6b.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_ThirdClauseIntegralCombination
import Definitions.hex_5a.hex_b3.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PLinkThU
import Definitions.hex_9b.hex_89.Def_Formalism_FormalGroupLog_FormalGroupLogProofs_ChainRule
import Definitions.hex_b7.hex_b7.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_TestVectorMemSchwartzBruhat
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

theorem Formalism.L2.KerInert.JetIntegrality.int_inv {φ : PowerSeries ℂ_[p]} (h1 : PowerSeries.constantCoeff φ = 1)
    (hφ : ∀ n, IsIntP (PowerSeries.coeff n φ)) : ∀ n, IsIntP (PowerSeries.coeff n φ⁻¹) := by sorry
