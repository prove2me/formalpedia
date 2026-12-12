-- Prove2me | Theorems.hex_5b.hex_9d.Thm_SymBoolFunc_endpoint_params_all
-- name    : SymBoolFunc.endpoint_params_all
-- status  : Proved
-- author  : @Chengu Wang
-- created : 2026-12-12T20:46:17.00779+00:00
-- url     : https://prove2.me/theorems/5b9d485f-a6b4-54db-b315-be876933b7de
-- title:
--   Parameter inequalities of Theorem 9.2 for large $\Lambda$
-- statement:
--   Let $0<c_1\le1/2$, $c_S=c_1^2/4$, and let $C_E,C_K,C_h,C_F\ge0$. Let $X_0$ be a real number such that $\log x\le0.05\,c_S\sqrt x$ for every $x\ge X_0$. Let $\Lambda\ge X_0$ satisfy
--   $$\Lambda\ge\max\Bigl(2(C_h+C_E+C_K+11),\ \frac{8(C_h+6)}{c_1},\ \frac{e^{200}}{c_S},\ \frac{107}{0.03635\,c_S}\Bigr)^2,\qquad \Lambda\ge\frac{C_h+4+0.0505\,C_Fc_1}{0.03635\,c_S}.$$
--   Let $M\ge2$, $\ell>1$, $r=\Lambda\ell M$, $m=\lfloor r/\sqrt\Lambda\rfloor$, $w\ge1$, and let $S,\kappa,H_0,K$ be real with $c_Sw^2r\le S\le c_1^2w^2r$, $\kappa\ge c_1w/(4M)$, $H_0=C_EM\ell/w$ and $K\le C_KM\ell/(\Lambda w)$. Then
--   1. $m\ge1$;
--   2. $(C_h+3)\ell+H_0+8\le m$;
--   3. $(C_h+2)\ell+4\le\kappa m$;
--   4. $m\,e^{200}\le S$;
--   5. $K\le m$;
--   6. $C_h\ell+m\log(S/m)+105m+4\le0.977\,\frac S{10w}-0.0505\,C_Fc_1M\ell$;
--   7. $23m<r$.
--
--   These are the absorption inequalities (9.7) and the consequences of (9.2) used in the proof of Theorem 9.2; they supply the parameter hypotheses of the final contradiction.
--
--   **Formalization Note.** All quantities are abstract reals here; in the application $M,\ell,\Lambda,r$ are the scale parameters (4.2), $S,\kappa,w$ the agreement parameters (4.15), $H_0$ and $K$ come from Proposition 6.7, and $C_F$ is the far-sector constant.
-- source:
--   X. Sun, C. Wang, Degree Lower Bounds for Symmetric Boolean Functions, arXiv:2611.26446v1, https://arxiv.org/abs/2611.26446, Section 9.1 and Section 9.4, equations (9.2) and (9.7) in the proof of Theorem 9.2. Lean source: https://github.com/wcgbg/sym-bool-func-deg/blob/4d9a59ca028f5098e3cd303ebea71ac7882a842c/lean/SymBoolFunc/EndpointComparison.lean#L1464-L1536

import Mathlib
import Definitions.hex_47.hex_94.Def_SymBoolFunc_Basic
import Definitions.hex_38.hex_e7.Def_SymBoolFunc_Moments
import Definitions.hex_42.hex_d2.Def_SymBoolFunc_Cube
import Definitions.hex_87.hex_21.Def_SymBoolFunc_Multilinear
import Definitions.hex_38.hex_90.Def_SymBoolFunc_Degree
import Definitions.hex_7c.hex_80.Def_SymBoolFunc_BinomialTransform
import Definitions.hex_b0.hex_d4.Def_SymBoolFunc_DegreeMoments
import Definitions.hex_8b.hex_f0.Def_SymBoolFunc_BinomialTilt
import Definitions.hex_18.hex_a6.Def_SymBoolFunc_BinomialWeights
import Definitions.hex_71.hex_b6.Def_SymBoolFunc_Coordinates
import Definitions.hex_98.hex_4c.Def_SymBoolFunc_StandingParameters
import Definitions.hex_3f.hex_7c.Def_SymBoolFunc_HankelRank
import Definitions.hex_f8.hex_27.Def_SymBoolFunc_FiniteRecurrence
import Definitions.hex_cf.hex_7a.Def_SymBoolFunc_TwoSidedRecurrence
import Definitions.hex_97.hex_af.Def_SymBoolFunc_SequencePolynomial
import Definitions.hex_34.hex_21.Def_SymBoolFunc_MinimalPolynomial
import Definitions.hex_62.hex_9b.Def_SymBoolFunc_CircleCoefficients
import Definitions.hex_f5.hex_8c.Def_SymBoolFunc_FlatWindow
import Definitions.hex_4d.hex_bd.Def_SymBoolFunc_FlatteningPolynomial
import Definitions.hex_ea.hex_38.Def_SymBoolFunc_DeterminantSize
import Definitions.hex_e5.hex_2c.Def_SymBoolFunc_AsymptoticParameters
import Definitions.hex_f9.hex_b9.Def_SymBoolFunc_CentralRationalStructure
import Definitions.hex_f8.hex_c3.Def_SymBoolFunc_CentralRecurrenceTheorem
import Definitions.hex_ca.hex_9d.Def_SymBoolFunc_AgreementInterval
import Definitions.hex_b9.hex_ef.Def_SymBoolFunc_AnalyticCircleSeries
import Definitions.hex_62.hex_2a.Def_SymBoolFunc_Companion
import Definitions.hex_24.hex_f3.Def_SymBoolFunc_CoefficientNorm
import Definitions.hex_ab.hex_57.Def_SymBoolFunc_ConfluentProducts
import Definitions.hex_f7.hex_3d.Def_SymBoolFunc_CyclotomicFactorization
import Definitions.hex_aa.hex_09.Def_SymBoolFunc_PadicBounds
import Definitions.hex_e6.hex_69.Def_SymBoolFunc_RecurrenceArithmetic
import Definitions.hex_09.hex_6a.Def_SymBoolFunc_AngularCount
import Definitions.hex_20.hex_b5.Def_SymBoolFunc_RationalCoeff
import Definitions.hex_2f.hex_0a.Def_SymBoolFunc_CoefficientHilbertSpace
import Definitions.hex_d8.hex_a9.Def_SymBoolFunc_ModelSpace
import Definitions.hex_d4.hex_9b.Def_SymBoolFunc_GeometricTails
import Definitions.hex_07.hex_86.Def_SymBoolFunc_EndpointTest
import Definitions.hex_4f.hex_ec.Def_SymBoolFunc_Prediction
import Definitions.hex_65.hex_ad.Def_SymBoolFunc_RationalFilter
import Definitions.hex_e5.hex_8c.Def_SymBoolFunc_Separation
import Definitions.hex_8e.hex_e9.Def_SymBoolFunc_Heights
import Definitions.hex_f3.hex_33.Def_SymBoolFunc_CircleWeights
import Definitions.hex_0b.hex_01.Def_SymBoolFunc_ContourIdentity
import Definitions.hex_d4.hex_6e.Def_SymBoolFunc_AveragedRays
import Definitions.hex_c4.hex_04.Def_SymBoolFunc_AnnihilatorApprox
import Definitions.hex_b2.hex_1e.Def_SymBoolFunc_FarSector
import Definitions.hex_ae.hex_18.Def_SymBoolFunc_ElementaryEndpointTest
import Definitions.hex_4f.hex_90.Def_SymBoolFunc_EndpointComparison

namespace SymBoolFunc

open Filter Polynomial Finset

variable {Λs : ℝ} {n : ℕ} {S : Standing Λs n} {C : CentralData S}

variable {W : WorkingBlock C} {η : ℝ}

set_option maxHeartbeats 800000 in
-- many real-arithmetic steps in one declaration

theorem endpoint_params_all {M ℓ Λ r w Sg κ H₀ K c₁ CE CK Ch CF X₀ : ℝ} {m : ℕ}
    (hc1 : 0 < c₁) (hc1' : c₁ ≤ 1 / 2) (hCE : 0 ≤ CE) (hCK : 0 ≤ CK) (hCh : 0 ≤ Ch)
    (hCF : 0 ≤ CF)
    (hX₀ : ∀ x : ℝ, X₀ ≤ x → Real.log x ≤ 0.05 * (c₁ ^ 2 / 4) * Real.sqrt x) (hΛX : X₀ ≤ Λ)
    (hΛs₀ : (max (max (2 * (Ch + CE + CK + 11)) (8 * (Ch + 6) / c₁))
      (max (Real.exp 200 / (c₁ ^ 2 / 4)) (107 / (0.03635 * (c₁ ^ 2 / 4))))) ^ 2 ≤ Λ)
    (hΛd : (Ch + 4 + 0.0505 * CF * c₁) / (0.03635 * (c₁ ^ 2 / 4)) ≤ Λ)
    (hM : 2 ≤ M) (hℓ : 1 < ℓ) (hr : r = Λ * ℓ * M) (hm : m = ⌊r / Real.sqrt Λ⌋₊)
    (hw : 1 ≤ w) (hSlo : c₁ ^ 2 / 4 * w ^ 2 * r ≤ Sg) (hShi : Sg ≤ c₁ ^ 2 * w ^ 2 * r)
    (hκlo : c₁ * w / (4 * M) ≤ κ) (hH₀ : H₀ = CE * M * ℓ / w)
    (hK : K ≤ CK * M * ℓ / (Λ * w)) :
    1 ≤ m ∧ (Ch + 3) * ℓ + H₀ + 8 ≤ m ∧ (Ch + 2) * ℓ + 4 ≤ κ * m ∧
      m * Real.exp 200 ≤ Sg ∧ K ≤ m ∧
      Ch * ℓ + m * Real.log (Sg / m) + 105 * m + 4 ≤
        0.977 * (1 / (10 * w)) * Sg - 0.0505 * CF * c₁ * M * ℓ ∧ 23 * (m : ℝ) < r := by sorry

end SymBoolFunc
