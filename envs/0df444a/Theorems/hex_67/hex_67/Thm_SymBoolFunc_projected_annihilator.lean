-- Prove2me | Theorems.hex_67.hex_67.Thm_SymBoolFunc_projected_annihilator
-- name    : SymBoolFunc.projected_annihilator
-- status  : Proved
-- author  : @Chengu Wang
-- created : 2026-12-12T20:45:21.308692+00:00
-- url     : https://prove2.me/theorems/67675498-9cee-52a7-8155-c24668774e12
-- title:
--   The projected annihilator $A_\circ$
-- statement:
--   Let $A,P\in\mathbb C[z]$ with $P$ monic, $P(0)\ne0$, $P\mid A$ and $A\ne0$. Write the roots of $P$, with multiplicity, as $\lambda_1,\dots,\lambda_d$, let $\hat\lambda_i=\lambda_i/|\lambda_i|$ be their radial projections to the unit circle, and let $T=\sum_i\bigl|\log|\lambda_i|\bigr|$ be the total drift of $P$. Then there is a polynomial $A_\circ\in\mathbb C[z]$ with
--   1. $\deg A_\circ=\deg A$;
--   2. $|A_\circ(0)|=|A(0)|$;
--   3. $|A_\circ(z)|\le e^{T}|A(z)|$ for every $|z|=1$;
--   4. the multiset $\{\hat\lambda_1,\dots,\hat\lambda_d\}$ is contained (with multiplicity) in the multiset of roots of $A_\circ$.
--
--   In the paper $A_\circ$ is obtained by replacing each root factor $1-z/\lambda_i$ of $P\mid A$ by $1-z/\hat\lambda_i$. Applying the angular count (Lemma 5.7) to $A_\circ$, with the short annihilator $A$ of (5.1), gives part (c) of Proposition 5.8.
-- source:
--   X. Sun, C. Wang, Degree Lower Bounds for Symmetric Boolean Functions, arXiv:2611.26446v1, https://arxiv.org/abs/2611.26446, Section 5.5, construction of $A_\circ$ before Proposition 5.8. Lean source: https://github.com/wcgbg/sym-bool-func-deg/blob/4d9a59ca028f5098e3cd303ebea71ac7882a842c/lean/SymBoolFunc/AngularCount.lean#L371-L423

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

theorem projected_annihilator (Ac Pc : ℂ[X]) (hPc : Pc.Monic) (h0 : Pc.eval 0 ≠ 0)
    (hdvd : Pc ∣ Ac) (hAc : Ac ≠ 0) :
    ∃ Ao : ℂ[X], Ao.natDegree = Ac.natDegree ∧ ‖Ao.eval 0‖ = ‖Ac.eval 0‖ ∧
      (∀ z : ℂ, ‖z‖ = 1 → ‖Ao.eval z‖ ≤ Real.exp (totalDrift Pc) * ‖Ac.eval z‖) ∧
      Pc.roots.map circProj ≤ Ao.roots := by sorry

end SymBoolFunc
