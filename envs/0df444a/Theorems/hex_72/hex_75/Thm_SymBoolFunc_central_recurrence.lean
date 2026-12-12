-- Prove2me | Theorems.hex_72.hex_75.Thm_SymBoolFunc_central_recurrence
-- name    : SymBoolFunc.central_recurrence
-- status  : Proved
-- author  : @Chengu Wang
-- created : 2026-12-12T20:45:03.238964+00:00
-- url     : https://prove2.me/theorems/727527ec-c7c8-5300-8bab-e0d569a62702
-- title:
--   Theorem 4.1 (Central recurrence)
-- statement:
--   Standing data: a real number $\Lambda_*$, an integer $n\ge0$, and a nonconstant Boolean profile $F$ on $\{0,\dots,n\}$ whose deficit $n-\deg q_F$ is at least $r=\lceil\Lambda_*^{2/3}n^{1/3}\ell^{2/3}\rceil$, where $\ell=\log(n+3)$. Let $Z_k=2F(k)-1$ for $0\le k\le n$ be its sign word, and let $M=\lfloor\sqrt{n/r}\rfloor$, $R=r/M$. Put
--   $$c_1=\frac{e^{-3/2}}{32},\qquad C_d=4\bigl(10+224e^{3}\bigr),\qquad u_0=c_1M^2R .$$
--   **Theorem.** For large $\Lambda$ the following holds for all standing data. There are a two-sided rational sequence $y=(y_k)_{k\in\mathbb Z}$ and a polynomial $P\in\mathbb Q[z]$ such that
--   1. $P$ is the minimal polynomial of $y$ (monic, $y$ satisfies $P$, and $P$ divides every polynomial that $y$ satisfies);
--   2. its degree $d$ satisfies
--   $$1\le d\le C_dM^2\ell ;$$
--   3. there are integers $a\ge0$ and $N$ with $2a+N=n+1$ and $N\ge u_0$ such that $y_k=Z_k$ for all $a\le k<a+N$ (a centered block of length at least $u_0$).
--
--   This is the first main step of the proof: the vanishing of $r$ moments forces the sign word to satisfy, near the center, a linear recurrence of order only $O(M^2\ell)$. All later sections study this recurrence $y$, its minimal polynomial $P$, and the interval where $y$ agrees with $Z$.
--
--   **Formalization Note.** "For large $\Lambda$" is `∀ᶠ Λ_* in atTop, ∀ᶠ n in atTop`. The standing data form the structure `Standing`, and the conclusion is the nonemptiness of the structure `CentralData`, which records $y,P$, items 1–3, and the block $a,\dots,a+N-1$.
-- source:
--   X. Sun, C. Wang, Degree Lower Bounds for Symmetric Boolean Functions, arXiv:2611.26446v1, https://arxiv.org/abs/2611.26446, Section 4.2, Theorem 4.1 (proved in Section 4.6). Lean source: https://github.com/wcgbg/sym-bool-func-deg/blob/4d9a59ca028f5098e3cd303ebea71ac7882a842c/lean/SymBoolFunc/CentralRecurrenceTheorem.lean#L112-L263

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

namespace SymBoolFunc

open Filter Polynomial

theorem central_recurrence :
    ∀ᶠ Λs : ℝ in atTop, ∀ᶠ n : ℕ in atTop, ∀ S : Standing Λs n, Nonempty (CentralData S) := by sorry

end SymBoolFunc
