-- Prove2me | Theorems.hex_52.hex_ea.Thm_GlobalTheory_CompanionTheory_GE_UV_vanish_of_ker_cok
-- name    : GlobalTheory.CompanionTheory.GE.UV.vanish_of_ker_cok
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-05T20:16:07.056363+00:00
-- url     : https://prove2.me/theorems/52eaac81-7f0f-5b51-9110-b3abdc70e9e4
-- title:
--   UV: vanish of ker cok
-- statement:
--   The UV construction uses the vanish of ker cok property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UniformVanishingOfGradedNoetherian.lean#L49-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UniformVanishingOfGradedNoetherian.lean#L49-L76

import Mathlib
import Definitions.hex_e1.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UniformVanishing
import Definitions.hex_24.hex_48.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallySubsingletonCohTwistZOfIsProjOver
import Definitions.hex_47.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_SumNegOnePowFinrankEqZero
import Definitions.hex_af.hex_60.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExactAndSurjectiveAppOfExactOfEpi
import Definitions.hex_d9.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KerOpsComm
import Definitions.hex_7e.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SpanSectionsAllAffinesOfCoverStatement
import Definitions.hex_ec.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KernelOperatorsEventuallyGenerateStatement
import Definitions.hex_72.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CokernelSequenceOperatorSequenceStatement
import Definitions.hex_73.hex_55.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UniformVanishingOfGradedNoetherian
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh GlobalTheory.CompanionTheory.GE
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GE GlobalTheory.CompanionTheory.GE.UV

theorem GlobalTheory.CompanionTheory.GE.UV.vanish_of_ker_cok {X : Scheme.{0}} (H : ReciprocityTheory.ChartRestriction.G.Semi.LB X) (hH : H.IsLB)
    {M : ℕ → X.Modules} (τ : ∀ e, M e ⟶ M (e + 1)) (n : ℤ)
    (h0 : ∀ q, 0 < q → Subsingleton (GlobalTheory.coh (GlobalTheory.twistZ (M 0) H n) q))
    (hK : ∀ e q, 0 < q → Subsingleton (GlobalTheory.coh (GlobalTheory.twistZ (kernel (τ e)) H n) q))
    (hC : ∀ e q, 0 < q → Subsingleton (GlobalTheory.coh (GlobalTheory.twistZ (cokernel (τ e)) H n) q)) :
    ∀ e q, 0 < q → Subsingleton (GlobalTheory.coh (GlobalTheory.twistZ (M e) H n) q) := by sorry
