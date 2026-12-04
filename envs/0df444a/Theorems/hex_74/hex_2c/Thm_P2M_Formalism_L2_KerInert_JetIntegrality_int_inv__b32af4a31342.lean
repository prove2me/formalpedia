-- Prove2me | Theorems.hex_74.hex_2c.Thm_P2M_Formalism_L2_KerInert_JetIntegrality_int_inv__b32af4a31342
-- name    : P2M_Formalism_L2_KerInert_JetIntegrality_int_inv__b32af4a31342
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T11:56:12.72817+00:00
-- url     : https://prove2.me/theorems/742c4b8b-a696-511b-abc5-5aa5935391da
-- title:
--   P2 M Formalism L2 Ker Inert Jet Integrality int inv  b32af4a31342: P2 M Formalism L2 Ker Inert Jet Integrality int inv  b32af4a31342
-- statement:
--   The P2 M Formalism L2 Ker Inert Jet Integrality int inv  b32af4a31342 construction uses the P2 M Formalism L2 Ker Inert Jet Integrality int inv  b32af4a31342 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/TestVectorMemSchwartzBruhat.lean#L554-L566
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/TestVectorMemSchwartzBruhat.lean#L554-L566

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
open Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
variable {p : ℕ} [Fact p.Prime]

theorem P2M_Formalism_L2_KerInert_JetIntegrality_int_inv__b32af4a31342 {φ : PowerSeries ℂ_[p]} (h1 : ‖PowerSeries.constantCoeff φ‖ = 1)
    (hφ : ∀ n, IsIntP (PowerSeries.coeff n φ)) : ∀ n, IsIntP (PowerSeries.coeff n φ⁻¹) := by sorry

alias «Formalism».«L2».«KerInert».«JetIntegrality».«int_inv'» := P2M_Formalism_L2_KerInert_JetIntegrality_int_inv__b32af4a31342
