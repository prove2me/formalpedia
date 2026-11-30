-- Prove2me | Theorems.hex_4d.hex_e8.Thm_GlobalTheory_ThetaParam_theta_param_integral
-- name    : GlobalTheory.ThetaParam.theta_param_integral
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T08:08:56.453034+00:00
-- url     : https://prove2.me/theorems/4de8f0ad-fbc1-513e-beef-ea589b439323
-- title:
--   Theta Param: theta param integral
-- statement:
--   The Theta Param construction uses the theta param integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ThetaTranslationCompEqCocycleMul.lean#L310-L443
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ThetaTranslationCompEqCocycleMul.lean#L310-L443

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_2c.hex_31.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormJetExpNegMulLe
import Definitions.hex_6c.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IdealPeriodLatticeOfCurveDatum
import Definitions.hex_4e.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddThetaFunctionExistenceUniqueness
import Definitions.hex_d3.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaTranslationCompEqCocycleMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
open GlobalTheory GlobalTheory.ThetaParam
open PowerSeries
variable {p : ℕ} [Fact p.Prime]

theorem GlobalTheory.ThetaParam.theta_param_integral : ∀ (D : D7), Inp D → ∀ (p : ℕ) [Fact p.Prime] (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) (g : GL3Theta.G1 p), GL3Theta.At D cc δ g → ∀ t0, GL3Theta.IsTwoTorsionPointUnkilled D g.abelian₂ t0 → (p ≠ 2 → IntegralMv ((ePhi1 g.lam g.abelian₂ g.C g.wq)⁻¹ * g.atU (GL3Theta.th0 g.abelian₂ t0)) ∧ ∀ (y : ℂ) (N : ℕ), Nat.Coprime N p → (N : ℂ) * y ∈ g.abelian₂ → IntegralMv ((ePhi1 g.lam g.abelian₂ g.C g.wq)⁻¹ * g.atU (U1 g.abelian₂ y (GL3Theta.th0 g.abelian₂ t0)))) ∧ ((p = 2 ∨ jacobiSym (-(D.host.d : ℤ)) p = 1) → IntegralMv (g.atU (GL3Theta.th0 g.abelian₂ t0)) ∧ ∀ (y : ℂ) (N : ℕ), Nat.Coprime N p → (N : ℂ) * y ∈ g.abelian₂ → IntegralMv (g.atU (U1 g.abelian₂ y (GL3Theta.th0 g.abelian₂ t0)))) := by sorry
