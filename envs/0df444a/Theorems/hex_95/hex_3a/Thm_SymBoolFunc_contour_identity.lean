-- Prove2me | Theorems.hex_95.hex_3a.Thm_SymBoolFunc_contour_identity
-- name    : SymBoolFunc.contour_identity
-- status  : Proved
-- author  : @Chengu Wang
-- created : 2026-12-12T20:46:27.487268+00:00
-- url     : https://prove2.me/theorems/953aeeaa-dc34-5384-ac40-bb44e457b690
-- title:
--   Lemma 7.2 (Contour identity)
-- statement:
--   Let $v:\mathbb Z\to\mathbb C$ be a two-sided sequence with minimal polynomial $P_v$ (monic, satisfied by $v$ at every shift, and dividing every polynomial that $v$ satisfies). Suppose every root $a$ of $P_v$ has drift $|\log|a||\le\eta$, and let $\tau>\eta$. Let $n\ge0$ and let $f$ be any complex polynomial. Write $\bar n=\lfloor n/2\rfloor$, let $\mathcal S_f(z)=\sum_{k=0}^n\gamma_kz^k$ with $\gamma_k=(-1)^k\binom nkf(n-2k)$ be the generating function of $f$, and let $\widetilde{\mathcal S}_f(z)=z^{\bar n}\mathcal S_f(1/z)=\sum_{k=0}^n\gamma_kz^{\bar n-k}$. Define the two series of (6.7),
--   $$R^{\rm in}_v(z)=\sum_{j\ge0}v_{\bar n+j}z^j,\qquad R^{\rm out}_v(z)=-\sum_{j\ge1}v_{\bar n-j}z^{-j}.$$
--   Then
--   $$\langle f,v\rangle=\frac1{2\pi i}\oint_{|z|=e^{-\tau}}\frac{R^{\rm in}_v(z)\,\widetilde{\mathcal S}_f(z)}{z}\,dz-\frac1{2\pi i}\oint_{|z|=e^{\tau}}\frac{R^{\rm out}_v(z)\,\widetilde{\mathcal S}_f(z)}{z}\,dz,$$
--   with both circles positively oriented, where $\langle f,v\rangle=\sum_{k=0}^n(-1)^k\binom nkf(n-2k)\,v_k$.
--
--   In the proof of the far-sector bound (Lemma 7.4) this identity, applied to the far component of the retained recurrence, expresses its pairing with a test as a contour integral that is then deformed onto the boundary of the far annular sector.
--
--   **Formalization Note.** $R^{\rm in}_v$ and $R^{\rm out}_v$ are `gfInner v n` and `gfOuter v n`, defined as unconditional sums (`tsum`), and $\widetilde{\mathcal S}_f$ is `testGFTilde n f`.
-- source:
--   X. Sun, C. Wang, Degree Lower Bounds for Symmetric Boolean Functions, arXiv:2611.26446v1, https://arxiv.org/abs/2611.26446, Section 7.2, Lemma 7.2 (lem:contour-identity). Lean source: https://github.com/wcgbg/sym-bool-func-deg/blob/4d9a59ca028f5098e3cd303ebea71ac7882a842c/lean/SymBoolFunc/ContourIdentity.lean#L250-L375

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
import Definitions.hex_4f.hex_ec.Def_SymBoolFunc_Prediction
import Definitions.hex_65.hex_ad.Def_SymBoolFunc_RationalFilter
import Definitions.hex_e5.hex_8c.Def_SymBoolFunc_Separation
import Definitions.hex_8e.hex_e9.Def_SymBoolFunc_Heights
import Definitions.hex_f3.hex_33.Def_SymBoolFunc_CircleWeights
import Definitions.hex_0b.hex_01.Def_SymBoolFunc_ContourIdentity

namespace SymBoolFunc

open Polynomial Finset

theorem contour_identity {v : ℤ → ℂ} {Pv : ℂ[X]} (hv : IsMinimalPolynomial v Pv) {η τ : ℝ}
    (hroots : ∀ a ∈ Pv.roots, rootDrift a ≤ η) (hτ : η < τ) (n : ℕ) (f : ℂ[X]) :
    testPairing n f v =
      (2 * Real.pi * Complex.I)⁻¹ *
        ((∮ z in C(0, Real.exp (-τ)), gfInner v n z * testGFTilde n f z / z) -
          ∮ z in C(0, Real.exp τ), gfOuter v n z * testGFTilde n f z / z) := by sorry

end SymBoolFunc
