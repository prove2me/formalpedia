-- Prove2me | Theorems.hex_69.hex_4a.Thm_SymBoolFunc_defect_angle_range
-- name    : SymBoolFunc.defect_angle_range
-- status  : Proved
-- author  : @Chengu Wang
-- created : 2026-12-12T20:45:03.697758+00:00
-- url     : https://prove2.me/theorems/694aba5e-c092-5bec-86e9-7c1418e4fd0d
-- title:
--   Equation (4.17) (Defect angle range: $1.99\kappa\le\alpha_t\le2.02\kappa$)
-- statement:
--   Work under the standing data and central data of Theorem 4.1, and let $t$ be a working block (condition (W): $0\le2t<n$, $y_k=Z_k$ for $t<k<n-t$, and $u-1\ge u_0$ with $u=n-2t$). Put $\kappa=u/n$ and let $\alpha_t\in(0,\pi)$ be the defect angle, $(2\cos(\alpha_t/2))^n=\binom nt$. For large $\Lambda$: if $u\le n/128$, then
--   $$1.99\,\kappa\le\alpha_t\le2.02\,\kappa .$$
--
--   This sharpens Lemma 3.6(d) on working blocks, where the error term $\sqrt{8\log(n+1)/n}$ is negligible compared with $\kappa\ge c_1/(4M)$. It locates the defect angle in terms of the length $u$ of the agreement interval and is used in the root counts of Section 8 and the endpoint test of Section 9.
--
--   **Formalization Note.** "For large $\Lambda$" is `∀ᶠ Λ_* in atTop, ∀ᶠ n in atTop`; the statement is quantified over all `Standing`, `CentralData` and `WorkingBlock` data.
-- source:
--   X. Sun, C. Wang, Degree Lower Bounds for Symmetric Boolean Functions, arXiv:2611.26446v1, https://arxiv.org/abs/2611.26446, Section 4.7, equation (4.17). Lean source: https://github.com/wcgbg/sym-bool-func-deg/blob/4d9a59ca028f5098e3cd303ebea71ac7882a842c/lean/SymBoolFunc/AgreementInterval.lean#L323-L381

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

namespace SymBoolFunc

open Filter Polynomial

variable {Λs : ℝ} {n : ℕ} {S : Standing Λs n}

theorem defect_angle_range :
    ∀ᶠ Λs : ℝ in atTop, ∀ᶠ n : ℕ in atTop, ∀ (S : Standing Λs n) (C : CentralData S)
      (W : WorkingBlock C), (W.u : ℝ) ≤ n / 128 →
      1.99 * W.kappa ≤ defectAngle n W.t ∧ defectAngle n W.t ≤ 2.02 * W.kappa := by sorry

end SymBoolFunc
