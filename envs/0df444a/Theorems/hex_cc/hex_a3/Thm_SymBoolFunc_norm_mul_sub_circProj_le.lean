-- Prove2me | Theorems.hex_cc.hex_a3.Thm_SymBoolFunc_norm_mul_sub_circProj_le
-- name    : SymBoolFunc.norm_mul_sub_circProj_le
-- status  : Proved
-- author  : @Chengu Wang
-- created : 2026-12-12T20:45:21.093998+00:00
-- url     : https://prove2.me/theorems/cca3d9d3-8e8c-5438-b860-77036aab1fe5
-- title:
--   Projecting a root to the unit circle costs a factor at most $e^{|\log|\lambda||}$
-- statement:
--   Let $\lambda\in\mathbb C\setminus\{0\}$, let $\hat\lambda=\lambda/|\lambda|$ be its radial projection to the unit circle, and let $|\rho|=\bigl|\log|\lambda|\bigr|$ be its drift. Then for every $z$ with $|z|=1$,
--   $$|\lambda|\,|z-\hat\lambda|\le e^{|\rho|}\,|z-\lambda| .$$
--   Equivalently, $\bigl|1-z/\hat\lambda\bigr|\le e^{|\rho|}\bigl|1-z/\lambda\bigr|$ on the unit circle.
--
--   This is the factor-by-factor estimate in the construction of the projected annihilator $A_\circ$ in Section 5.5: replacing each root factor $1-z/\lambda_i$ of $P$ in $A$ by $1-z/\hat\lambda_i$ multiplies $|A|$ on the circle by at most $e^{T}$, where $T$ is the total drift.
-- source:
--   X. Sun, C. Wang, Degree Lower Bounds for Symmetric Boolean Functions, arXiv:2611.26446v1, https://arxiv.org/abs/2611.26446, Section 5.5, discussion before Proposition 5.8; auxiliary lemma of the Lean formalization. Lean source: https://github.com/wcgbg/sym-bool-func-deg/blob/4d9a59ca028f5098e3cd303ebea71ac7882a842c/lean/SymBoolFunc/AngularCount.lean#L299-L345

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
import Definitions.hex_09.hex_6a.Def_SymBoolFunc_AngularCount

namespace SymBoolFunc

open Filter Polynomial Real MeasureTheory

variable {Λs : ℝ} {n : ℕ} {S : Standing Λs n}

theorem norm_mul_sub_circProj_le {a z : ℂ} (ha : a ≠ 0) (hz : ‖z‖ = 1) :
    ‖a‖ * ‖z - circProj a‖ ≤ Real.exp (rootDrift a) * ‖z - a‖ := by sorry

end SymBoolFunc
