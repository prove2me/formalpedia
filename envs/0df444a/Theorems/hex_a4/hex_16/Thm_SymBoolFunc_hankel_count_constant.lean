-- Prove2me | Theorems.hex_a4.hex_16.Thm_SymBoolFunc_hankel_count_constant
-- name    : SymBoolFunc.hankel_count_constant
-- status  : Proved
-- author  : @Chengu Wang
-- created : 2026-12-12T20:45:03.691526+00:00
-- url     : https://prove2.me/theorems/a416e25b-f60c-581a-b8ea-636774555631
-- title:
--   Equation (5.2) (Hankel count: $d\log(4\sqrt d)\le C_HM^2\ell^2$)
-- statement:
--   Work under the standing data of Section 4.1, with $\ell=\log(n+3)$ and $M=\lfloor\sqrt{n/r}\rfloor$, and let $(y,P)$ be central data as in Theorem 4.1, with $d=\deg P$. There is an absolute constant $C_H>0$ such that, for large $\Lambda$, for all standing data and all central data,
--   $$d\log(4\sqrt d)\le C_H\,M^2\ell^2 .$$
--
--   Combined with the first part of Corollary 5.3, this bounds the number of roots carrying a small component: $k\log(1/\varepsilon)\le C_HM^2\ell^2$. It is used in the root counts of Section 8.
--
--   **Formalization Note.** "For large $\Lambda$" is `∀ᶠ Λ_* in atTop, ∀ᶠ n in atTop`; the constant is chosen before $\Lambda_*$ and $n$.
-- source:
--   X. Sun, C. Wang, Degree Lower Bounds for Symmetric Boolean Functions, arXiv:2611.26446v1, https://arxiv.org/abs/2611.26446, Section 5.2, Corollary 5.3 (second part), equation (5.2). Lean source: https://github.com/wcgbg/sym-bool-func-deg/blob/4d9a59ca028f5098e3cd303ebea71ac7882a842c/lean/SymBoolFunc/RecurrenceArithmetic.lean#L543-L598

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
import Definitions.hex_62.hex_2a.Def_SymBoolFunc_Companion
import Definitions.hex_24.hex_f3.Def_SymBoolFunc_CoefficientNorm
import Definitions.hex_ab.hex_57.Def_SymBoolFunc_ConfluentProducts
import Definitions.hex_f7.hex_3d.Def_SymBoolFunc_CyclotomicFactorization
import Definitions.hex_aa.hex_09.Def_SymBoolFunc_PadicBounds
import Definitions.hex_e6.hex_69.Def_SymBoolFunc_RecurrenceArithmetic

namespace SymBoolFunc

open Filter Polynomial Finset

variable {Λs : ℝ} {n : ℕ} {S : Standing Λs n}

theorem hankel_count_constant :
    ∃ CH : ℝ, 0 < CH ∧ ∀ᶠ Λs : ℝ in atTop, ∀ᶠ n : ℕ in atTop, ∀ (S : Standing Λs n)
      (C : CentralData S),
      (C.d : ℝ) * Real.log (4 * Real.sqrt C.d) ≤ CH * (scaleM Λs n : ℝ) ^ 2 * ellOf n ^ 2 := by sorry

end SymBoolFunc
