-- Prove2me | Theorems.hex_9b.hex_f0.Thm_APSCounting893_Main_uniform_rational_formula_evaluation
-- name    : APSCounting893.Main.uniform_rational_formula_evaluation
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T15:49:52.684135+00:00
-- url     : https://prove2.me/theorems/9bf0df97-914d-5e8f-a5b0-c3056057274e
-- title:
--   Uniform constant-depth rational formula evaluation is in CH
-- statement:
--   Let $f_x$ be an ordinary polynomial-time uniform family of constant-free rational formulas with one fixed depth bound $D$. Each input gate $i$ receives a rational number represented by an integer numerator $a_{x,i}$ and positive denominator $b_{x,i}$. Suppose the input representation-bit language is at counting level $j$ and both binary lengths are uniformly bounded by $2^{c(|x|+1)^d}$.
--
--   There exists a positive-denominator rational representation $\rho_x$ of the actual formula output such that
--   $$\operatorname{value}(\rho_x)=f_x\bigl((a_{x,i}/b_{x,i})_i\bigr).$$
--   Its ordinary numerator, sign and denominator bit language lies at the fixed hierarchy level
--   $$j+17+4439D,$$
--   and there are fixed constants $C,E$ bounding both output binary lengths by $2^{C(|x|+1)^E}$ for every word $x$.
--
--   The depth, hierarchy level and resource constants precede all inputs. Fan-in may be exponential. The representation need not be reduced, and its sign is the actual sign of its integer numerator, including the zero case. This gives the bounded-depth rational-arithmetic transfer used for uniform resultant coefficient access.
-- source:
--   Andrews–Garg–Schost, Hilbert’s Nullstellensatz is in the Counting Hierarchy, Section 6.1, Lemma 6.1 and its proof, PDF pp. 44–45, https://arxiv.org/pdf/2602.17904; Agarwal–Hari–Pandey–Shukla, STOC 2027 submission #893, Theorem 6.4, p. 26.

import Definitions.hex_8d.hex_55.Def_APSCounting893_Main_UniformRationalFormulas
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
set_option autoImplicit false
open APSCounting893.Main Turing.MultiTapeTM

theorem APSCounting893.Main.uniform_rational_formula_evaluation
    (f : Word → ConstantFreeRationalFormula Word) (v : Word → Word → RationalPair) (D j c d : ℕ)
    (hUniform : UniformRationalFormulaFamily f) (hDepth : ∀ x,(f x).depth≤D)
    (hBits : AtCHLevel j (RationalInputBitLanguage v))
    (hNum : ∀ x i,(v x i).1.natAbs.bits.length ≤ 2^polyBound c d x.length)
    (hDenHeight : ∀ x i,(v x i).2.bits.length ≤ 2^polyBound c d x.length)
    (hDen : ∀ x i,0<(v x i).2) :
    ∃ (rho : Word → RationalPair) (C E : ℕ),
      AtCHLevel (j+17+4439*D) (RationalOutputBitLanguage rho) ∧
      (∀ x,0<(rho x).2) ∧
      (∀ x,(rho x).1.natAbs.bits.length≤2^polyBound C E x.length ∧
        (rho x).2.bits.length≤2^polyBound C E x.length) ∧
      (∀ x,(rho x).value=(f x).eval (fun i => (v x i).value)) := by sorry
