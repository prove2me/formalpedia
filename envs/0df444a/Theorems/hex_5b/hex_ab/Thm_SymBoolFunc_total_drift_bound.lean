-- Prove2me | Theorems.hex_5b.hex_ab.Thm_SymBoolFunc_total_drift_bound
-- name    : SymBoolFunc.total_drift_bound
-- status  : Proved
-- author  : @Chengu Wang
-- created : 2026-12-12T20:45:03.728076+00:00
-- url     : https://prove2.me/theorems/5baba753-dd86-563a-be0a-b6182580d037
-- title:
--   Corollary 5.5 (Total drift)
-- statement:
--   Work under the standing data and central data $(y,P)$ of Theorem 4.1, with $d=\deg P$, and let $t$ be a working block satisfying (W): $0\le2t<n$, $y_k=Z_k$ for $t<k<n-t$, and $u-1\ge u_0$ where $u=n-2t$. Write the roots of $P$, with multiplicity, as $\lambda_i=-e^{\rho_i+i\theta_i}$, and let
--   $$T=\sum_{i=1}^d|\rho_i|=\sum_{i=1}^d\bigl|\log|\lambda_i|\bigr|$$
--   be their **total drift**. Then
--   $$T\,(u-2d)\le2d\log d .$$
--
--   Thus on a long agreement interval the roots of $P$ lie, on average, very close to the unit circle. This gives part (b) of Proposition 5.8, $T\le C_TM^2\ell^2/u$, which bounds the cost of projecting the roots to the circle.
--
--   **Formalization Note.** $u-2d$ is a real difference (it may be negative). No "large $\Lambda$" assumption is needed.
-- source:
--   X. Sun, C. Wang, Degree Lower Bounds for Symmetric Boolean Functions, arXiv:2611.26446v1, https://arxiv.org/abs/2611.26446, Section 5.3, Corollary 5.5 and equation (5.5). Lean source: https://github.com/wcgbg/sym-bool-func-deg/blob/4d9a59ca028f5098e3cd303ebea71ac7882a842c/lean/SymBoolFunc/RecurrenceArithmetic.lean#L823-L875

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

theorem total_drift_bound (C : CentralData S) (W : WorkingBlock C) :
    totalDrift C.Pc * ((W.u : ℝ) - 2 * C.d) ≤ 2 * C.d * Real.log C.d := by sorry

end SymBoolFunc
