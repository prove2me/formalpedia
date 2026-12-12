-- Prove2me | Theorems.hex_be.hex_a1.Thm_SymBoolFunc_norm_det_add_le
-- name    : SymBoolFunc.norm_det_add_le
-- status  : Proved
-- author  : @Chengu Wang
-- created : 2026-12-12T20:45:03.399783+00:00
-- url     : https://prove2.me/theorems/bea1b106-91c5-5aaa-a4ce-c2106f9f83be
-- title:
--   Determinant of a low-rank matrix plus a small perturbation
-- statement:
--   Let $0\le k\le d$ be integers and let $\mathsf A,\mathsf E$ be complex $d\times d$ matrices with $\operatorname{rank}\mathsf A\le d-k$. Let $0\le\varepsilon\le1$, and suppose $|\mathsf A_{ij}|\le2$ and $|\mathsf E_{ij}|\le\varepsilon$ for all entries. Then
--   $$\bigl|\det(\mathsf A+\mathsf E)\bigr|\le(4\sqrt d)^d\,\varepsilon^k .$$
--
--   This is the determinant estimate in the proof of Corollary 5.3: the integer Hankel matrix of the sign word is split into the Hankel matrix of $y-y_{\mathcal Z}$, of rank at most $d-k$, and that of a small component $y_{\mathcal Z}$.
-- source:
--   X. Sun, C. Wang, Degree Lower Bounds for Symmetric Boolean Functions, arXiv:2611.26446v1, https://arxiv.org/abs/2611.26446, Section 5.2, proof of Corollary 5.3; auxiliary lemma of the Lean formalization. Lean source: https://github.com/wcgbg/sym-bool-func-deg/blob/4d9a59ca028f5098e3cd303ebea71ac7882a842c/lean/SymBoolFunc/RecurrenceArithmetic.lean#L382-L437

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

theorem norm_det_add_le {d k : ℕ} (hk : k ≤ d) (A E : Matrix (Fin d) (Fin d) ℂ)
    (hrank : A.rank ≤ d - k) {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hA : ∀ i j, ‖A i j‖ ≤ 2) (hE : ∀ i j, ‖E i j‖ ≤ ε) :
    ‖(A + E).det‖ ≤ (4 * Real.sqrt d) ^ d * ε ^ k := by sorry

end SymBoolFunc
