-- Prove2me | Theorems.hex_4a.hex_57.Thm_GlobalTheory_LogDR_StabTheta_theta_iotaMulti
-- name    : GlobalTheory.LogDR.StabTheta.theta_iotaMulti
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T12:53:32.01152+00:00
-- url     : https://prove2.me/theorems/4a578793-de29-5e78-85c2-81d7fd96a2e7
-- title:
--   Stab Theta: theta iota Multi
-- statement:
--   The Stab Theta construction uses the theta iota Multi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EulerContractionChartForms.lean#L62-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EulerContractionChartForms.lean#L62-L86

import Definitions.hex_a1.hex_e6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsEulerContraction
import Definitions.hex_55.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EulerContractionChartForms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.LogDR
open GlobalTheory GlobalTheory.LogDR GlobalTheory.LogDR.StabTheta
variable {K : Type} [Field K]

theorem GlobalTheory.LogDR.StabTheta.theta_iotaMulti (A : Subring K) {n : ℕ} (x : Fin n → Kˣ) (J : Finset (Fin n)) (i : Fin n)
    (θ : abelian₂ K →ₗ[K] abelian₂ K) (hx : ∀ j, (x j : K) ∈ A) (hθ : IsEulerContraction x i θ) :
    ∀ (q : ℕ) (v : Fin (q + 1) → Ω[K⁄ℤ]), (∀ k, v k ∈ Set.range (frame x J)) →
      θ (ExteriorAlgebra.ιMulti K (q + 1) v) ∈ spanForms (A : Set K) (Set.range (frame x J)) q := by sorry
