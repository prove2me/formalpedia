-- Prove2me | Theorems.hex_9e.hex_b5.Thm_GlobalTheory_CompanionTheory_Ar_PB_mem_antisymSpace_of_pointwise
-- name    : GlobalTheory.CompanionTheory.Ar.PB.mem_antisymSpace_of_pointwise
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T00:51:01.518662+00:00
-- url     : https://prove2.me/theorems/9eb52094-efe2-518a-ac09-e8215aaa368e
-- title:
--   PB: mem antisym Space of pointwise
-- statement:
--   The PB construction uses the mem antisym Space of pointwise property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/EtaleLocalizationAtPrimeTensorOfEtaleAway.lean#L11-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/EtaleLocalizationAtPrimeTensorOfEtaleAway.lean#L11-L22

import Mathlib
import Definitions.hex_67.hex_1a.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_PairRelationOfScaledRatio
import Definitions.hex_1b.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_Antisymmetric_Statements
import Definitions.hex_65.hex_11.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_EtaleLocalizationAtPrimeTensorOfEtaleAway
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB
open MvPolynomial GroundTheory.Heights₂.Heights

theorem GlobalTheory.CompanionTheory.Ar.PB.mem_antisymSpace_of_pointwise :
    ∀ (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N j : ℕ) (R : MvPolynomial (Ψ × Fin N) ℝ),
      R.IsHomogeneous (antisymDegree Ψ N + 1) →
      (∀ (τ : Ψ) (a b : Fin N), (b : ℕ) = a + 1 → ((b : ℕ) < j ∨ j ≤ (a : ℕ)) →
        ∀ lam : Ψ × Fin N → ℝ, eval lam R + eval (lam ∘ Equiv.swap (τ, a) (τ, b)) R = 0) →
      R ∈ antisymSpace Ψ N j := by sorry
