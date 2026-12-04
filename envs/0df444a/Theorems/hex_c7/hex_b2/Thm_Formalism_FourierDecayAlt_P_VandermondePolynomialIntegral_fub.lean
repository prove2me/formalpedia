-- Prove2me | Theorems.hex_c7.hex_b2.Thm_Formalism_FourierDecayAlt_P_VandermondePolynomialIntegral_fub
-- name    : Formalism.FourierDecayAlt.P.VandermondePolynomialIntegral.fub
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T18:16:47.815151+00:00
-- url     : https://prove2.me/theorems/c7b2d7d7-0fa4-584c-9ddb-c9a004d7ec59
-- title:
--   Vandermonde Polynomial Integral: fub
-- statement:
--   The Vandermonde Polynomial Integral construction uses the fub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/OrbSplitPt.lean#L182-L208
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/OrbSplitPt.lean#L182-L208

import Definitions.hex_76.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TopFirstOfParts
import Definitions.hex_d8.hex_5b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Imports
import Definitions.hex_94.hex_fe.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbSplitPt
import Theorems.hex_d7.hex_3a.Thm_Formalism_FourierDecayAlt_P_AdicNeighbourhood_Near_prod
import Theorems.hex_a6.hex_b3.Thm_Formalism_FourierDecayAlt_P_Dx2_OrbJ_fub
import Theorems.hex_89.hex_4b.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_LW_prod
import Theorems.hex_29.hex_cc.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_Ent_prod
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod
import Theorems.hex_9a.hex_ff.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_prod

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
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]

theorem Formalism.FourierDecayAlt.P.VandermondePolynomialIntegral.fub [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] (Bs : B.RealPlaceData k r Wp Wq) (γ : B.Mat k r)
    (θ : B.SS k r → ℝ) (hθ : ∀ p : B.SS k r, θ p = θ (p.1, 0)) (F : B.Mat k r → (Wq →L[ℂ] Wp))
    (hI : Integrable (fun p => θ p • D.orbIntegrand Bs γ F p) Bs.μSS)
    (hR : ∀ᵐ x ∂(Bs.μW.prod Bs.μN),
      Integrable (rint Bs F ((Matrix.of x.1)⁻¹ * (Matrix.of x.2)⁻¹ * γ)) (Bs.μW'.prod Bs.μN)) :
    Integrable (lint Bs γ (fun x => θ (x, 0)) F) (Bs.μW.prod Bs.μN) ∧
      ∫ p, θ p • D.orbIntegrand Bs γ F p ∂Bs.μSS = ∫ x, lint Bs γ (fun x => θ (x, 0)) F x ∂(Bs.μW.prod Bs.μN) := by sorry
