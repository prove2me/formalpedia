-- Prove2me | Theorems.hex_d0.hex_b8.Thm_Formalism_FourierDecayAlt_P_VandermondePolynomialIntegral_orbJ_domL
-- name    : Formalism.FourierDecayAlt.P.VandermondePolynomialIntegral.orbJ_domL
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:27:51.083019+00:00
-- url     : https://prove2.me/theorems/d0b81476-971a-5e86-b88b-ca48f8aa98fc
-- title:
--   Vandermonde Polynomial Integral: orb J dom L
-- statement:
--   The Vandermonde Polynomial Integral construction uses the orb J dom L property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/OrbSplitPt.lean#L15-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/OrbSplitPt.lean#L15-L140

import Definitions.hex_76.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TopFirstOfParts
import Definitions.hex_d8.hex_5b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Imports
import Definitions.hex_94.hex_fe.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbSplitPt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate ENNReal
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.VandermondePolynomialIntegral
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants

theorem Formalism.FourierDecayAlt.P.VandermondePolynomialIntegral.orbJ_domL : ∃ c₃ : ℝ, ∀ (k r : ℕ) (Wp Wq : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
    [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] (Bs : B.RealPlaceData k r Wp Wq) (γ : B.Mat k r)
    (w : Equiv.Perm (Fin (r + 1))) (d : Fin (r + 1) → ℂ) (A : ℝ),
    γ ∈ B.GV k r → (∀ a, d a ≠ 0) → Zhat k r Bs.z Bs.z' γ = C2.monoP w d →
    0 < Gf k r Bs.z Bs.z' γ → c₃ * ((r : ℝ) + 1) ^ 2 * ((r : ℝ) * ((2 * r + k + 1 : ℕ) : ℝ) + 1) ≤ A →
    ∃ (θ : B.SS k r → ℝ) (maj : B.SS k r → ℝ), D.IsNormCut Bs γ (D.muR Bs γ w) θ ∧
      (∀ p : B.SS k r, θ p = θ (p.1, 0)) ∧ (∀ p : B.SS k r, Matrix.of p.1.2 ∈ Formalism.QuantumDeterminants.Nset k r → 0 < θ p) ∧
      Integrable maj Bs.μSS ∧
      ∀ (F : B.Mat k r → (Wq →L[ℂ] Wp)) (cF : ℝ), 0 ≤ cF →
        (∀ p, Bs.inSS p → ‖F (B.sgs p γ)‖ ≤ cF * B.gN (B.sgs p γ) ^ (-A)) →
        ∀ᵐ p ∂Bs.μSS, θ p * ‖F (B.sgs p γ)‖ ≤ cF * maj p := by sorry
