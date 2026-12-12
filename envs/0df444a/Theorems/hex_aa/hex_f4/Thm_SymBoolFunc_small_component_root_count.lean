-- Prove2me | Theorems.hex_aa.hex_f4.Thm_SymBoolFunc_small_component_root_count
-- name    : SymBoolFunc.small_component_root_count
-- status  : Proved
-- author  : @Chengu Wang
-- created : 2026-12-12T20:45:03.62341+00:00
-- url     : https://prove2.me/theorems/aaf456e1-1d30-54c2-8179-537cceb6840d
-- title:
--   Corollary 5.3, first part (Small components have few roots)
-- statement:
--   Work under the standing data and central data $(y,P)$ of Theorem 4.1, with $d=\deg P$, and let $t$ be a working block: $0\le2t<n$, $y_k=Z_k$ for $k\in I=\{t+1,\dots,n-t-1\}$, and $u-1\ge u_0$. Let $\mathcal Z\subset\mathbb C$ be a finite set and let
--   $$k=\sum_{\lambda\in\mathcal Z}\operatorname{mult}_P(\lambda)\ge1$$
--   be the total multiplicity of $P$ on $\mathcal Z$. Let $y_{\mathcal Z}$ be the **component** of $y$ on $\mathcal Z$: writing $y_k=\sum_\lambda p_\lambda(k)\lambda^k$ over the distinct roots of $P$, $y_{\mathcal Z}=\sum_{\lambda\in\mathcal Z}p_\lambda(k)\lambda^k$. Let $0<\varepsilon\le1$ and let $b\in\mathbb Z$ with $t<b$ and $b+2d-2<n-t$ (so that $b,\dots,b+2d-2\in I$). If
--   $$|y_{\mathcal Z}(b+i)|\le\varepsilon\qquad(0\le i<2d-1),$$
--   then
--   1. $1\le(4\sqrt d)^d\,\varepsilon^k$;
--   2. $k\log(1/\varepsilon)\le d\log(4\sqrt d)$.
--
--   A component of $y$ that is uniformly small on a window of $2d-1$ consecutive integers of the agreement interval can involve only few roots of $P$, because the corresponding integer Hankel matrix of the signs is nonsingular. With (5.2) this bounds the number of roots whose component is exponentially small; it is used in the root counts of Section 8.
--
--   **Formalization Note.** $y_{\mathcal Z}$ is defined via a Bézout identity $uP_{\mathcal Z}+vP_{\mathcal Z}^c=1$ between $P_{\mathcal Z}=\prod_{\lambda\in\mathcal Z}(z-\lambda)^{\operatorname{mult}_P(\lambda)}$ and the complementary factor $P^c_{\mathcal Z}$ of $P$, as $y_{\mathcal Z}=(vP_{\mathcal Z}^c)(\mathsf S)\,y$ with $\mathsf S$ the shift; this is the component above. Points of $\mathcal Z$ that are not roots of $P$ contribute multiplicity $0$. No "large $\Lambda$" assumption is needed.
-- source:
--   X. Sun, C. Wang, Degree Lower Bounds for Symmetric Boolean Functions, arXiv:2611.26446v1, https://arxiv.org/abs/2611.26446, Section 5.2, Corollary 5.3 (first part). Lean source: https://github.com/wcgbg/sym-bool-func-deg/blob/4d9a59ca028f5098e3cd303ebea71ac7882a842c/lean/SymBoolFunc/RecurrenceArithmetic.lean#L447-L534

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

theorem small_component_root_count (C : CentralData S) (W : WorkingBlock C) (Z : Finset ℂ)
    (_hk : 1 ≤ ∑ a ∈ Z, C.Pc.rootMultiplicity a) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (b : ℤ)
    (hb : (W.t : ℤ) < b) (hb' : b + 2 * C.d - 2 < (n : ℤ) - W.t)
    (hsmall : ∀ i : ℕ, i < 2 * C.d - 1 → ‖seqComponent C.Pc Z C.yc (b + i)‖ ≤ ε) :
    1 ≤ (4 * Real.sqrt C.d) ^ C.d * ε ^ (∑ a ∈ Z, C.Pc.rootMultiplicity a) ∧
      (∑ a ∈ Z, C.Pc.rootMultiplicity a : ℝ) * Real.log (1 / ε) ≤
        C.d * Real.log (4 * Real.sqrt C.d) := by sorry

end SymBoolFunc
