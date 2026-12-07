-- Prove2me | Theorems.hex_a4.hex_9f.Thm_GlobalTheory_T_moderate_eisenstein_holomorphic_ball
-- name    : GlobalTheory.T.moderate_eisenstein_holomorphic_ball
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T03:59:47.711566+00:00
-- url     : https://prove2.me/theorems/a49fcd5d-4ac5-518b-a8fe-2f07ba24ccb7
-- title:
--   T: moderate eisenstein holomorphic ball
-- statement:
--   The T construction uses the moderate eisenstein holomorphic ball property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ModerateEisensteinHolomorphicBallStatement.lean#L13-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ModerateEisensteinHolomorphicBallStatement.lean#L13-L18

import Mathlib
import Definitions.hex_b2.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModerateEisensteinHolomorphicBall
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_12.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoreConcl
import Definitions.hex_7c.hex_fc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__LanglandsSquareIntegrable_df33a606a46bb65f
import Definitions.hex_e8.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModerateEisensteinHolomorphicBallStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.EisRes
open GlobalTheory.Doubling (absE)
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.moderate_eisenstein_holomorphic_ball : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ →
    ∀ (n : ℕ) (J : Matrix (Fin n) (Fin n) E), IsHermND σ J → ∀ (H₀ : ℂ → GAd σ J → ℂ) (s₀ : ℂ) (r : ℝ) (V : Set ℂ),
    IsOpen V → 0 < r → Metric.closedBall s₀ r ⊆ V → (∀ s ∈ V, IsSmoothModerate σ J (H₀ s)) →
    (∀ μ, GlobalTheory.EisLine.IsModerateForm σ J μ → DifferentiableOn ℂ (fun s => μ (H₀ s)) V) → ∀ j : ℤ,
    GlobalTheory.UAut.IsSm σ J fun g => circleIntegral (fun z => (z - s₀) ^ j * H₀ z g) s₀ r := by sorry
