-- Prove2me | Theorems.hex_9c.hex_9a.Thm_GroundTheory_Automorphic_Sobolev_frozenOperator_comp_parametrix
-- name    : GroundTheory.Automorphic.Sobolev.frozenOperator_comp_parametrix
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-25T05:20:02.165596+00:00
-- url     : https://prove2.me/theorems/9c9a3f66-5f68-5eff-a5cb-24f43c3b25c1
-- title:
--   Sobolev: frozen Operator comp parametrix
-- statement:
--   The Sobolev construction uses the frozen Operator comp parametrix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/EllipticLocal.lean#L546-L553
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/EllipticLocal.lean#L546-L553

import Mathlib
import Definitions.hex_0e.hex_02.Def_GroundTheory_AutomorphicForms_PartialDifferential_EllipticOperators
import Definitions.hex_7a.hex_e0.Def_GroundTheory_AutomorphicForms_PartialDifferential_EllipticLocal
import Theorems.hex_b9.hex_f0.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_id

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.Sobolev
open TemperedDistribution MeasureTheory FourierTransform LineDeriv
open scoped SchwartzMap ENNReal ContDiff
noncomputable section
set_option linter.unusedSectionVars false
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
variable {m n : ℕ} (a : Fin n → 𝓢(E, ℂ)) (w : Fin n → Fin m → E) (x₀ : E)

theorem GroundTheory.Automorphic.Sobolev.frozenOperator_comp_parametrix {μ : ℝ} (hμ : 0 ≤ μ) (k : ℕ) :
    P0 a w x₀ ∘L Qop a w x₀ μ k = ContinuousLinearMap.id ℂ 𝓢'(E, ℂ) - Rop a w x₀ μ k := by sorry
