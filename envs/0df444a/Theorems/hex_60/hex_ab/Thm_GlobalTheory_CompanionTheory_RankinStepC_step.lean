-- Prove2me | Theorems.hex_60.hex_ab.Thm_GlobalTheory_CompanionTheory_RankinStepC_step
-- name    : GlobalTheory.CompanionTheory.RankinStepC.step
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:17:04.284823+00:00
-- url     : https://prove2.me/theorems/60abea8b-6e5d-5c4b-af10-746d91fa2899
-- title:
--   Rankin Step C: step
-- statement:
--   The Rankin Step C construction uses the step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CongruenceSubgroupCosetDecomposition.lean#L215-L303
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CongruenceSubgroupCosetDecomposition.lean#L215-L303

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_2b.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CongruenceSubgroupCosetDecomposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GroundTheory.LocalField GroundTheory.Automorphic
open GroundTheory.Automorphic.GLnLocal (integralGL mem_integralGL_iff uniformizer irreducible_uniformizer)
open ValuativeRel IsLocalRing
open scoped ValuativeRel
open Ad3 Ad3.R
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinStepC
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

theorem GlobalTheory.CompanionTheory.RankinStepC.step (ω : Fˣ →* ℂˣ) {n : ℕ} (f : GL (Fin 2) F → ℂ) (hn : 1 ≤ n)
    (hker : unitFiltrationUnits F n ≤ ω.ker)
    (hf : ∀ x d, GammaZeroLevelMembership n x d → ∀ g, f (g * x) = ((ω d : ℂˣ) : ℂ) * f g)
    {ϖ ϖ' : Fˣ} (h1 : ord (ϖ : F) = 1) (h2 : ord (ϖ' : F) = 1) {β β' : F} {x : GL (Fin 2) F} {d : Fˣ}
    (hx : GammaZeroLevelMembership n x d) (hβ : β ∈ 𝒪[F]) (hβ' : β' ∈ 𝒪[F])
    (hc : valuation F (x 0 0 * β + x 0 1 - β' * (x 1 0 * β + x 1 1)) ≤ Pv F) (g : GL (Fin 2) F) :
    f (g * x * upm ϖ β) = ((ω d : ℂˣ) : ℂ) * f (g * upm ϖ' β') := by sorry
