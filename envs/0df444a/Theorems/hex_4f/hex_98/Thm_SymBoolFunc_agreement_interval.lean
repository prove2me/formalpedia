-- Prove2me | Theorems.hex_4f.hex_98.Thm_SymBoolFunc_agreement_interval
-- name    : SymBoolFunc.agreement_interval
-- status  : Proved
-- author  : @Chengu Wang
-- created : 2026-12-12T20:45:03.570746+00:00
-- url     : https://prove2.me/theorems/4f988694-72c0-5404-a9a0-20daaebc8e64
-- title:
--   The agreement interval: full agreement or a working block with a first defect
-- statement:
--   Work under the standing data of Section 4.1 (real $\Lambda_*$, integer $n$, a nonconstant profile $F$ on $\{0,\dots,n\}$ of deficit at least $r$, with sign word $Z$), and let $y,P,d$ be central data as in Theorem 4.1, with $u_0=c_1M^2R$. A **working block** for these data is an integer $t$ with $0\le 2t<n$ such that, with $u=n-2t$ and $I=\{t+1,\dots,n-t-1\}$,
--
--   - **(W)** $y_k=Z_k$ for all $k\in I$, and $u-1\ge u_0$.
--
--   It **has a defect** if
--
--   - **(D)** $y_t\ne Z_t$.
--
--   **Statement.** For large $\Lambda$, for all standing data and all central data $(y,P)$ for them, one of the following holds:
--   1. (*full agreement*) $y_k=Z_k$ for all $0\le k\le n$, and $t=0$ is a working block;
--   2. there exist standing data $F'$ (with the same $\Lambda_*$ and $n$), central data $(y',P')$ for $F'$, and a working block $t$ for them satisfying (D).
--
--   In the paper, the second case arises from the *first defect*: $t$ is the largest integer with $0\le t<n/2$ and $y_t\ne Z_t$ or $y_{n-t}\ne Z_{n-t}$, and, after replacing $F$ by $k\mapsto F(n-k)$ and $y$ by $k\mapsto y_{n-k}$ if needed, $y_t\ne Z_t$. The working block (W) and the defect (D) are the setting of Sections 5–9.
--
--   **Formalization Note.** "For large $\Lambda$" is `∀ᶠ Λ_* in atTop, ∀ᶠ n in atTop`. Standing data, central data and working blocks are the Lean structures `Standing`, `CentralData` and `WorkingBlock`; (D) is `WorkingBlock.HasDefect`. The second alternative is purely existential: the Lean statement does not record that $F'$, $y'$ are the (possibly reflected) $F$, $y$.
-- source:
--   X. Sun, C. Wang, Degree Lower Bounds for Symmetric Boolean Functions, arXiv:2611.26446v1, https://arxiv.org/abs/2611.26446, Section 4.7 (the agreement interval and the first defect). Lean source: https://github.com/wcgbg/sym-bool-func-deg/blob/4d9a59ca028f5098e3cd303ebea71ac7882a842c/lean/SymBoolFunc/AgreementInterval.lean#L156-L262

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

theorem agreement_interval :
    ∀ᶠ Λs : ℝ in atTop, ∀ᶠ n : ℕ in atTop, ∀ (S : Standing Λs n) (C : CentralData S),
      (∃ W : WorkingBlock C, W.t = 0 ∧ ∀ k : ℕ, k ≤ n → C.yc k = S.Z k) ∨
      ∃ (S' : Standing Λs n) (C' : CentralData S') (W : WorkingBlock C'), W.HasDefect := by sorry

end SymBoolFunc
