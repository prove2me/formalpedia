-- Prove2me | Theorems.hex_93.hex_49.Thm_SymBoolFunc_angular_count
-- name    : SymBoolFunc.angular_count
-- status  : Proved
-- author  : @Chengu Wang
-- created : 2026-12-12T20:45:21.205959+00:00
-- url     : https://prove2.me/theorems/934944f4-a0e9-5f36-87ee-659ad5a1c5bb
-- title:
--   Lemma 5.7 (Angular count)
-- statement:
--   There is an absolute constant $C>0$ with the following property. Let $m\ge1$ be an integer and $h\ge1$ real, and let $A_\circ\in\mathbb C[z]$ satisfy
--   $$\deg A_\circ<m,\qquad|A_\circ(0)|\ge1,\qquad|A_\circ(z)|\le e^h\ \ (|z|=1).$$
--   For $x,z$ on the unit circle let $\operatorname{dist}(z,x)=|\arg(z/x)|\in[0,\pi]$ be their angular distance. Then for every $x$ with $|x|=1$ and every $s\ge0$,
--   $$\#\{\text{zeros }z\text{ of }A_\circ:\ |z|=1,\ \operatorname{dist}(z,x)\le s\}\le C\bigl(ms+\sqrt{mh}\bigr),$$
--   where zeros are counted with multiplicity.
--
--   A polynomial of moderate height cannot have many zeros crowded on a short arc of the unit circle. Applied to the projected annihilator $A_\circ$ (built from the short annihilator $A$ by projecting the roots of $P$ to the circle), it gives part (c) of Proposition 5.8: the roots of $P$ are spread out in angle.
-- source:
--   X. Sun, C. Wang, Degree Lower Bounds for Symmetric Boolean Functions, arXiv:2611.26446v1, https://arxiv.org/abs/2611.26446, Section 5.4, Lemma 5.7. Lean source: https://github.com/wcgbg/sym-bool-func-deg/blob/4d9a59ca028f5098e3cd303ebea71ac7882a842c/lean/SymBoolFunc/AngularCount.lean#L164-L286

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

theorem angular_count :
    ∃ Cang : ℝ, 0 < Cang ∧ ∀ (m : ℕ) (h : ℝ) (A : ℂ[X]), 1 ≤ m → 1 ≤ h → A.natDegree < m →
      1 ≤ ‖A.eval 0‖ → (∀ z : ℂ, ‖z‖ = 1 → ‖A.eval z‖ ≤ Real.exp h) →
      ∀ x : ℂ, ‖x‖ = 1 → ∀ s : ℝ, 0 ≤ s →
        ((A.roots.filter (fun z ↦ ‖z‖ = 1 ∧ circDist z x ≤ s)).card : ℝ) ≤
          Cang * (m * s + Real.sqrt (m * h)) := by sorry

end SymBoolFunc
